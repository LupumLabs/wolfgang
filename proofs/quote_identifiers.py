#!/usr/bin/env python3
"""Quote generated Greek Lean identifiers without changing their spelling."""
from pathlib import Path
import argparse
import unicodedata


def prepare(text: str) -> str:
    output: list[str] = []
    cursor = 0
    while cursor < len(text):
        start = cursor
        if text.startswith('--', cursor):
            end = text.find('\n', cursor)
            cursor = len(text) if end < 0 else end + 1
        elif text.startswith('/-', cursor):
            cursor += 2
            depth = 1
            while depth and cursor < len(text):
                if text.startswith('/-', cursor):
                    depth += 1
                    cursor += 2
                elif text.startswith('-/', cursor):
                    depth -= 1
                    cursor += 2
                else:
                    cursor += 1
            if depth:
                raise ValueError('unterminated block comment')
        elif text[cursor] in ('"', '«'):
            close = '"' if text[cursor] == '"' else '»'
            cursor += 1
            while cursor < len(text) and text[cursor] != close:
                if close == '"' and text[cursor] == '\\':
                    cursor += 1
                cursor += 1
            if cursor >= len(text):
                raise ValueError('unterminated string or quoted identifier')
            cursor += 1
        elif text[cursor].isalpha() or text[cursor] == '_':
            cursor += 1
            while cursor < len(text) and (
                text[cursor].isalnum() or text[cursor] in "_'"
                or unicodedata.category(text[cursor]).startswith('M')
            ):
                cursor += 1
            token = text[start:cursor]
            if any('GREEK' in unicodedata.name(c, '') for c in token):
                if token in {'λ', 'Π', 'Σ'}:
                    raise ValueError('ambiguous Greek syntax token: ' + token)
                output.append('«' + token + '»')
                continue
        else:
            cursor += 1
        output.append(text[start:cursor])
    return ''.join(output)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    source = args.source.read_text(encoding='utf-8')
    prepared = prepare(source)
    args.destination.write_text(prepared, encoding='utf-8')


if __name__ == '__main__':
    main()
