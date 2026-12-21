#!/usr/bin/env python3
"""Compute the stop-and-wait pair rank table and write its Lean fixture.

SW(1, 1) of RQ19 §3.9 for the Frozen/Assimilation pair, from the three idle
startups: send from idle, at most one silent wait in command transport,
application with a fresh hidden stage, at most one silent wait in report
transport, receipt of (stage, value). Every joint belief reachable by the
13-symbol alphabet gets its least attractor rank to a named law, counting
every microevent one (§6.4), and its successor index per symbol. The table is
data only: the kernel recomputes every successor from the extracted bodies and
checks each rank locally, so an error here can only make the Lean check fail.
Without --write the tracked output is compared. Standard library only.
"""

import argparse
from collections import deque
from pathlib import Path

PROOFS = Path(__file__).resolve().parent
TARGET = PROOFS / "Ethos/Verification/ChannelTable.lean"
LEANS = (-1, 0, 1)
LAWS = ("Frozen", "Assimilation")
SENDS = (0, -1, 1)  # `channel.kernel.sends`: none, toward deficiency, toward excess
STAGES = ("Now", "OneBack")
# `channel.kernel.environment`: wait, the three outputs, the six packets.
ENVIRONMENT = (("wait",),) + tuple(("apply", y) for y in LEANS) + tuple(
    ("receive", stage, value) for stage in STAGES for value in LEANS)


def sat(value):
    return max(-1, min(1, value))


def step(law, state, event):
    """Successors of one hidden state under one public microevent."""
    phase, old, current, pending = state
    kind = phase[0]
    if kind == "I" and event[0] == "send" and pending is None:
        yield (("C", event[1], 0), old, current, None)
    elif kind == "C" and event == ("wait",) and phase[2] < 1 and pending is None:
        yield (("C", phase[1], phase[2] + 1), old, current, None)
    elif kind == "C" and event[0] == "apply" and pending is None:
        output = sat(current + phase[1])
        if output == event[1]:
            following = current if law == "Frozen" else output
            for stage in STAGES:
                yield (("R", 0), current, following, stage)
    elif kind == "R" and event == ("wait",) and phase[1] < 1 and pending is not None:
        yield (("R", phase[1] + 1), old, current, pending)
    elif kind == "R" and event[0] == "receive" and pending == event[1]:
        value = current if pending == "Now" else old
        if value == event[2]:
            yield (("I",), old, current, None)


def successor(belief, event):
    components = tuple(frozenset(target for state in part for target in step(law, state, event))
                       for law, part in zip(LAWS, belief))
    phases = {state[0] for part in components for state in part}
    return components if phases else None


def named(belief):
    return sum(1 for part in belief if part) == 1


def phase_of(belief):
    return next(state[0] for part in belief for state in part)


def events_of(belief):
    """The 13 positions: three sends, then the environment's ten symbols."""
    return [("send", u) for u in SENDS] + list(ENVIRONMENT)


def enumerate_table():
    starts = [tuple(frozenset((("I",), p, l, None) for l in LEANS) for _ in LAWS) for p in LEANS]
    index = {}
    order = []
    queue = deque()
    for start in starts:
        index[start] = len(order); order.append(start); queue.append(start)
    edges = {}
    while queue:
        belief = queue.popleft()
        row = []
        for event in events_of(belief):
            target = successor(belief, event)
            if target is None:
                row.append(None)
                continue
            if target not in index:
                index[target] = len(order); order.append(target); queue.append(target)
            row.append(index[target])
        edges[belief] = row
    infinite = None
    rank = {belief: (0 if named(belief) else infinite) for belief in order}
    changed = True
    while changed:
        changed = False
        for belief in order:
            if named(belief):
                continue
            idle = phase_of(belief)[0] == "I"
            row = edges[belief][:3] if idle else edges[belief][3:]
            targets = [order[j] for j in row if j is not None]
            values = [rank[t] for t in targets]
            if not values or (not idle and any(v is None for v in values)):
                continue
            known = [v for v in values if v is not None]
            if not known:
                continue
            best = 1 + (min(known) if idle else max(known))
            if rank[belief] is None or best < rank[belief]:
                rank[belief] = best; changed = True
    if any(value is None for value in rank.values()):
        raise ValueError("a pair belief is trapped; the table expects every belief winning")
    return order, edges, rank, [index[start] for start in starts]


def mask(part):
    bits = 0
    for _phase, old, current, pending in part:
        layer = {None: 0, "Now": 1, "OneBack": 2}[pending]
        bits |= 1 << (layer * 9 + (old + 1) * 3 + (current + 1))
    return bits


PULLS = {0: "none", -1: "(some .«ΠρὸςἜλλειψιν»)", 1: "(some .«ΠρὸςὙπερβολήν»)"}


def lean_phase(phase):
    if phase[0] == "I":
        return ".Idle"
    if phase[0] == "C":
        return f"(.Command {PULLS[phase[1]]} {phase[2]}#u8)"
    return f"(.Report {phase[1]}#u8)"


def lean_next(row):
    return "[" + ", ".join("none" if j is None else f"some {j}" for j in row) + "]"


def render():
    order, edges, rank, starts = enumerate_table()
    lines = [
        "-- @generated by proofs/channel_fixtures.py; do not edit.",
        "import Channel.Types",
        "",
        "open Aeneas Aeneas.Std",
        "",
        "namespace channel.kernel",
        "",
        "/-- One joint Frozen/Assimilation belief: its public phase, two 27-bit",
        "    component masks (pending layer major, then old lean, then current lean,",
        "    each in deficiency, mean, excess order), its claimed rank, and its",
        "    successor index after each of the three sends and the ten environment",
        "    symbols, `none` where the joint successor is empty. -/",
        "structure Entry where",
        "  phase : Phase",
        "  frozen : Nat",
        "  assimilation : Nat",
        "  rank : Nat",
        "  sendNext : List (Option Nat)",
        "  envNext : List (Option Nat)",
        "",
        f"/-- The {len(order)} reachable pair beliefs of SW(1, 1) from the three idle",
        "    startups, in breadth-first order. -/",
        "def table : List Entry := [",
    ]
    rows = []
    for belief in order:
        frozen, assimilation = belief
        row = edges[belief]
        rows.append(f"  ⟨{lean_phase(phase_of(belief))}, {mask(frozen)}, {mask(assimilation)}, "
                    f"{rank[belief]}, {lean_next(row[:3])},\n    {lean_next(row[3:])}⟩")
    lines.append(",\n".join(rows) + "]")
    if starts != [0, 1, 2]:
        raise ValueError("the startups must lead the breadth-first order")
    lines += ["", "end channel.kernel", ""]
    summary = {"beliefs": len(order), "edges": sum(1 for b in order for j in edges[b] if j is not None),
               "start_ranks": [rank[order[i]] for i in starts]}
    return "\n".join(lines), summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="adopt the regenerated fixture")
    args = parser.parse_args()
    text, summary = render()
    if args.write:
        TARGET.write_text(text, encoding="utf-8")
    elif not TARGET.exists() or TARGET.read_text(encoding="utf-8") != text:
        raise SystemExit("error: ChannelTable.lean differs from the computed table")
    print(f"Channel table {'written' if args.write else 'matches'}: {summary}")


if __name__ == "__main__":
    main()
