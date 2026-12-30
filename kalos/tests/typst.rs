use kalos::typst::{ErrorKind, MAX_SOURCE_BYTES, TypstJob, to_latex};
use proptest::prelude::*;

fn body(input: &str) -> String {
    to_latex(input)
        .expect("supported input")
        .split_once("\\begin{document}\n")
        .expect("document body")
        .1
        .to_owned()
}

#[test]
fn fixture_covers_the_authoring_profile() {
    let tex = body(include_str!("fixtures/typst-profile.typ"));
    assert!(tex.contains("\\section*{A reproducible brief}"));
    assert!(tex.contains("\\textbf{strong}"));
    assert!(tex.contains("\\emph{emphasized}"));
    assert!(tex.contains("100\\% \\& costs"));
    assert!(tex.contains("\\textbackslash{}input\\{not-a-file\\}"));
    assert!(tex.contains("\\textasciicircum{}\\textasciicircum{}41"));
    assert!(tex.contains("\\setcounter{enumi}{2}"));
    assert!(tex.contains("\\frac{a + b}{c}"));
    assert!(tex.contains("\\sqrt{a + b}"));
    assert!(!tex.contains("Comments are source-only"));
    assert_eq!(tex.matches("\\begin{itemize}").count(), 2);
    assert_eq!(tex.matches("\\end{itemize}").count(), 2);
    assert_eq!(tex.matches("\\end{document}").count(), 1);
}

#[test]
fn formulas_preserve_grouping_scripts_and_delimiters() {
    assert_eq!(body("$x_1^2$"), "\\(x_{1}^{2}\\)\n\\end{document}\n");
    assert!(body("$(a+b)/c$").contains("\\frac{a+b}{c}"));
    assert!(body("$(a+b)$").contains("\\((a+b)\\)"));
    assert!(body("$ x $ ").contains("\\[x\\]"));
    assert!(body("$x'_1^2$").contains("x_{1}^{\\prime 2}"));
    assert!(body("$\"a%b\"$").contains("\\text{a\\%b}"));
}

#[test]
fn unsupported_constructs_are_located_and_never_dropped() {
    for source in [
        "#include \"secret.typ\"",
        "#import \"@preview/pkg:1.0.0\"",
        "#set text(12pt)",
        "#show heading: it => it",
        "#let x = 1",
        "#read(\"secret\")",
        "#image(\"x.png\")",
        "#table([x])",
        "<label>",
        "@label",
        "https://example.com",
        "$unknown$",
        "$sqrt(x)$",
        "$a & b$",
        "/ term: description",
    ] {
        let error = to_latex(source).expect_err(source);
        assert_eq!(
            error.kind(),
            ErrorKind::UnsupportedSyntax,
            "{source}: {error}"
        );
        assert!(!error.range().is_empty());
        assert!(source.get(error.range()).is_some());
    }
    let error = to_latex("λ\n\n#let x = 1").expect_err("code is unsupported");
    assert_eq!(&"λ\n\n#let x = 1"[error.range()], "let x = 1");
}

#[test]
fn malformed_and_excessive_input_is_rejected() {
    assert_eq!(
        to_latex("$unclosed").expect_err("syntax").kind(),
        ErrorKind::Syntax
    );
    assert_eq!(
        to_latex(&"x".repeat(MAX_SOURCE_BYTES + 1))
            .expect_err("size")
            .kind(),
        ErrorKind::SourceTooLarge
    );
    assert!(to_latex(&format!("${}x{}$", "(".repeat(1000), ")".repeat(1000))).is_err());
    assert_eq!(
        to_latex("==== heading").expect_err("depth").kind(),
        ErrorKind::HeadingTooDeep
    );
    assert_eq!(
        to_latex("*$ x $*").expect_err("inline paragraph").kind(),
        ErrorKind::BlockInInline
    );
    assert_eq!(
        to_latex("0. bad").expect_err("zero").kind(),
        ErrorKind::InvalidNumber
    );
    assert_eq!(
        to_latex("\\u{0}").expect_err("NUL").kind(),
        ErrorKind::ControlCharacter
    );
    assert_eq!(
        to_latex("- a\n  - b\n    - c\n      - d\n        - e")
            .expect_err("list depth")
            .kind(),
        ErrorKind::ListTooDeep
    );
}

#[test]
fn job_retains_dotted_filenames_and_validates_input() {
    let job = TypstJob::new("notes/design.v1.TYP")
        .expect("Typst")
        .with_out_dir("out");
    assert_eq!(job.tex_path(), std::path::Path::new("out/design.v1.tex"));
    assert!(TypstJob::new("document.docx").is_err());
    assert!(TypstJob::new("").is_err());
}

proptest! {
    #[test]
    fn arbitrary_source_returns_a_document_or_a_located_error(source in ".{0,512}") {
        match to_latex(&source) {
            Ok(latex) => prop_assert!(latex.ends_with("\n\\end{document}\n"), "complete document"),
            Err(error) => prop_assert!(source.get(error.range()).is_some()),
        }
    }

    #[test]
    fn raw_tex_metacharacters_stay_literal(source in "[a-zA-Z0-9{}%$#&_\\\\^~ ]{1,128}") {
        let latex = body(&format!("`{source}`"));
        prop_assert_eq!(latex.matches("\\end{document}").count(), 1);
        prop_assert!(!latex.contains("\\input{"), "literal input command");
        prop_assert!(!latex.contains("^^"));
    }
}

#[test]
fn adversarial_chains_are_bounded_before_parser_tree_handling() {
    for source in [
        format!("${}b$", "a/".repeat(60_000)),
        format!("#{{{}true}}", "true and ".repeat(20_000)),
        format!("${}x{}$", "(".repeat(2000), ")".repeat(2000)),
        format!("${}b$", "ab.".repeat(20_000)),
        format!("$a{}$", "!".repeat(20_000)),
        format!("$a{}$", "^a".repeat(20_000)),
        format!("$a{}$", "_a".repeat(20_000)),
        format!("${}#{{{}true}}$", "a^".repeat(300), "true and ".repeat(300)),
        format!("`{}#{}`", "(".repeat(256), "(".repeat(257)),
        format!("// comment\r${}b$", "a/".repeat(20_000)),
        format!("`` ${}b$", "a/".repeat(20_000)),
        format!("https://example.com/* ${}b$", "a/".repeat(20_000)),
        format!("*// ${}b$", "a/".repeat(20_000)),
        format!("*/* ${}b$", "a/".repeat(20_000)),
        format!("${}#x/{}b$", "a/".repeat(300), "a/".repeat(300)),
        format!("${}#{{{}true}}$", "a/".repeat(300), "true and ".repeat(300)),
        format!("$x${}b", "ab.".repeat(20_000)),
        format!("$x$ // comment\n /* block */ {}b", "ab.".repeat(20_000)),
        format!("$\u{0600}$ {}b$", "a/".repeat(20_000)),
        format!("$\u{0600}// {}b$", "a/".repeat(20_000)),
        format!("$\u{0D4E}$ {}b$", "a/".repeat(20_000)),
        format!("{}$($) foo bar {}b", "- ".repeat(250), "ab.".repeat(20_000)),
        format!("${}$){}b$", "(".repeat(256), "a/".repeat(20_000)),
        format!("{}/*\n*/ $($) {}b$", "- ".repeat(250), "a/".repeat(20_000)),
        format!(
            "{}/*\n*/ - a\n    $($) {}b$",
            "- ".repeat(250),
            "a/".repeat(20_000)
        ),
        format!(
            "{}\n\u{00A0}\n$($) {}b$",
            "*_".repeat(130),
            "a/".repeat(20_000)
        ),
        format!("{}$($) {}b$", "= *a\n".repeat(130), "a/".repeat(20_000)),
        format!(
            "{}- a\n\n  $($) {}b$",
            "*_".repeat(130),
            "a/".repeat(20_000)
        ),
    ] {
        assert_eq!(
            to_latex(&source).expect_err("pre-parse bound").kind(),
            ErrorKind::SourceTooComplex,
            "expected SourceTooComplex for prefix {:?}",
            &source[..source.len().min(40)]
        );
    }
    for source in [
        format!("${}b$", "a/".repeat(500)),
        format!("#{{{}true}}", "true and ".repeat(500)),
        format!("${}x{}$", "(".repeat(250), ")".repeat(250)),
        format!("{}a", "- ".repeat(2000)),
        format!("{}x{}", "*_".repeat(200), "_*".repeat(200)),
    ] {
        assert!(to_latex(&source).is_err());
    }
}

#[test]
fn flat_prose_comments_and_equations_stay_within_budget() {
    let adjacent = "$a$".repeat(10_000);
    let tex = to_latex(&adjacent).expect("adjacent equations stay linear");
    assert_eq!(tex.matches("\\(a\\)").count(), 10_000);

    let escapes = format!("${}$", "\\u{61}".repeat(340));
    let tex = to_latex(&escapes).expect("repeated valid Unicode escapes succeed");
    assert!(tex.contains(&"a".repeat(340)));

    let flat_sum = format!("$a{}$ {}", "+a".repeat(512), "and ".repeat(600));
    let tex = to_latex(&flat_sum).expect("flat ASCII sum followed by prose succeeds");
    assert!(tex.contains("a+a"));

    let flat_mul = format!("$a{}$ {}", "×a".repeat(512), "and ".repeat(600));
    let tex = to_latex(&flat_mul).expect("flat Unicode multiplication followed by prose succeeds");
    assert!(tex.contains("a×a"));

    let standalone_at = format!("Use @ for mentions, {}", "and ".repeat(600));
    let tex = to_latex(&standalone_at).expect("standalone @ stays plain text");
    assert!(tex.contains("Use @ for mentions"));

    let ellipses_with_math = format!("{} $x$ {}", "...".repeat(200), "and ".repeat(600));
    let tex = to_latex(&ellipses_with_math).expect("repeated ellipsis shorthands succeed");
    assert_eq!(tex.matches('…').count(), 200);
    assert!(tex.contains("\\(x\\)"));

    let snake_case = format!("{} $x$ {}", "snake_case ".repeat(300), "and ".repeat(600));
    let tex = to_latex(&snake_case).expect("in-word underscores stay prose");
    assert!(tex.contains("snake\\_case"));

    let leading_comment = format!("/* {} */ $x$ {}", "a".repeat(300), "and ".repeat(600));
    let tex = to_latex(&leading_comment).expect("long leading block comment stays ignored");
    assert!(tex.contains("\\(x\\)"));

    let unicode_punct = "a.b•".repeat(600);
    let tex = to_latex(&unicode_punct).expect("Unicode punctuation resets dotted field chains");
    assert!(tex.contains("a.b•"));

    let raw_parens_512 = format!("`{}#{}`", "(".repeat(256), "(".repeat(256));
    let tex = to_latex(&raw_parens_512).expect("512 peak parens across hash stays within budget");
    assert!(tex.contains("\\#"));

    let comment_err = to_latex(&"//\n".repeat(257)).expect_err("257 line comments exceed 512 /");
    assert_eq!(comment_err.kind(), ErrorKind::SourceTooComplex);
    assert!(
        comment_err
            .to_string()
            .contains("Typst source exceeds the 512-unit syntax budget"),
        "{comment_err}"
    );
}

#[test]
fn large_prose_brief_with_punctuation_and_equations_succeeds() {
    use std::fmt::Write as _;

    let mut brief = String::from("= Long technical brief\n\n");
    for i in 1..=120 {
        let _ = writeln!(
            brief,
            "Section {i}: inputs, outputs, and invariants (for values in range, or not in range) \
             are checked; literal code `let x = {i};` stays prose, \
             with equation $x_({i})^2 + (a + b)/c = y_({i})$.\n"
        );
    }
    assert!(brief.len() > 20_000);
    let tex = to_latex(&brief).expect("large prose brief should stay within syntax budget");
    assert!(tex.contains("\\section*{Long technical brief}"));
    assert!(tex.contains("x_{120}^{2}"));
    assert!(tex.ends_with("\n\\end{document}\n"));
}

#[test]
fn repository_typst_documents_are_in_the_supported_profile() {
    for source in [
        include_str!("../TYPST_PROGRESS.typ"),
        include_str!("../TYPST_CORRECTNESS.typ"),
    ] {
        let _ = to_latex(source).expect("repository document belongs to the authoring profile");
    }
}

#[test]
fn list_text_cannot_become_a_label_and_numbering_cannot_overflow() {
    assert!(body("- [literal]").contains("\\item{} [literal]"));
    assert!(body("+ [literal]").contains("\\item{} [literal]"));
    assert!(to_latex("2147483647. last").is_ok());
    assert_eq!(
        to_latex("2147483647. last\n+ overflow")
            .expect_err("counter overflow")
            .kind(),
        ErrorKind::InvalidNumber
    );
    assert!(body("3. first\n+ next").contains("\\setcounter{enumi}{3}"));
}

#[test]
fn unicode_scripts_require_structural_math_attachments() {
    for input in ["$x₁₂$", "$x¹²$", "$x⁵⁶$", "$x_1₂$", "$x\\u{2081}\\u{2082}$"] {
        assert_eq!(
            to_latex(input).expect_err("Unicode scripts").kind(),
            ErrorKind::UnsupportedSyntax
        );
    }
    assert!(body("$x_(12)^34$").contains("x_{12}^{34}"));
    let prose = body("Prose x₁₂ and x¹².");
    assert!(prose.contains("x\\textsubscript{1}\\textsubscript{2}"));
    assert!(prose.contains("x\\textsuperscript{1}\\textsuperscript{2}"));
}

#[test]
fn numbering_bounds_follow_the_upstream_syntax_boundary() {
    assert_eq!(
        to_latex("2147483648. overflow")
            .expect_err("number overflow")
            .kind(),
        ErrorKind::InvalidNumber
    );
    let text = body("18446744073709551616. prose");
    assert!(text.starts_with("18446744073709551616. prose"));
    assert!(!text.contains("\\begin{enumerate}"));
}

#[test]
fn attachments_preserve_operator_classes_and_group_compound_bases() {
    for (source, command) in [
        ("sum", "sum"),
        ("product", "prod"),
        ("integral", "int"),
        ("lim", "lim"),
    ] {
        let tex = body(&format!("$ {source}_(i=1)^n x_i $"));
        assert!(
            tex.contains(&format!("\\{command} _{{i=1}}^{{n}}")),
            "{tex}"
        );
        assert!(!tex.contains(&format!("{{\\{command} ")));
    }
    assert!(body("$ ∑_(i=1)^n x_i $").contains("∑_{i=1}^{n}"));
    assert!(body("$(a+b)^2$").contains("{(a+b)}^{2}"));
}

#[test]
fn literal_glyphs_never_invoke_argument_taking_macros() {
    for input in [
        "The symbol √.",
        "`√ ⏞ ⏟ ⎴ ⎵ ⏜ ⏝`",
        "$\\u{221a}$",
        "$\\u{23de}$",
    ] {
        let tex = to_latex(input).expect("literal glyphs");
        assert!(!tex.contains("\\newunicodechar"));
        assert!(!tex.contains("\\ensuremath{\\sqrt}"));
    }
    assert!(body("√").contains("\\char\"221A\\relax"));
    assert!(body("`⏞`").contains("\\char\"23DE\\relax"));
    assert!(body("$√x$").contains("\\sqrt{x}"));
}

const EXPECTED_MATH_IDENTS: &[(&str, &str)] = &[
    ("alpha", "alpha"),
    ("beta", "beta"),
    ("gamma", "gamma"),
    ("delta", "delta"),
    ("epsilon", "varepsilon"),
    ("zeta", "zeta"),
    ("eta", "eta"),
    ("theta", "theta"),
    ("iota", "iota"),
    ("kappa", "kappa"),
    ("lambda", "lambda"),
    ("mu", "mu"),
    ("nu", "nu"),
    ("xi", "xi"),
    ("pi", "pi"),
    ("rho", "rho"),
    ("sigma", "sigma"),
    ("tau", "tau"),
    ("upsilon", "upsilon"),
    ("phi", "varphi"),
    ("chi", "chi"),
    ("psi", "psi"),
    ("omega", "omega"),
    ("Gamma", "Gamma"),
    ("Delta", "Delta"),
    ("Theta", "Theta"),
    ("Lambda", "Lambda"),
    ("Xi", "Xi"),
    ("Pi", "Pi"),
    ("Sigma", "Sigma"),
    ("Upsilon", "Upsilon"),
    ("Phi", "Phi"),
    ("Psi", "Psi"),
    ("Omega", "Omega"),
    ("infinity", "infty"),
    ("oo", "infty"),
    ("partial", "partial"),
    ("nabla", "nabla"),
    ("forall", "forall"),
    ("exists", "exists"),
    ("in", "in"),
    ("subset", "subset"),
    ("supset", "supset"),
    ("union", "cup"),
    ("inter", "cap"),
    ("without", "smallsetminus"),
    ("emptyset", "emptyset"),
    ("times", "times"),
    ("div", "div"),
    ("approx", "approx"),
    ("equiv", "equiv"),
    ("prop", "propto"),
    ("perp", "perp"),
    ("parallel", "parallel"),
    ("divides", "mid"),
    ("and", "land"),
    ("or", "lor"),
    ("not", "neg"),
    ("sum", "sum"),
    ("product", "prod"),
    ("integral", "int"),
    ("sin", "sin"),
    ("cos", "cos"),
    ("tan", "tan"),
    ("sec", "sec"),
    ("csc", "csc"),
    ("cot", "cot"),
    ("arcsin", "arcsin"),
    ("arccos", "arccos"),
    ("arctan", "arctan"),
    ("sinh", "sinh"),
    ("cosh", "cosh"),
    ("tanh", "tanh"),
    ("exp", "exp"),
    ("log", "log"),
    ("ln", "ln"),
    ("lg", "lg"),
    ("lim", "lim"),
    ("liminf", "liminf"),
    ("limsup", "limsup"),
    ("sup", "sup"),
    ("inf", "inf"),
    ("max", "max"),
    ("min", "min"),
    ("det", "det"),
    ("deg", "deg"),
    ("dim", "dim"),
    ("gcd", "gcd"),
    ("hom", "hom"),
    ("ker", "ker"),
    ("arg", "arg"),
    ("Pr", "Pr"),
];

#[test]
fn expanded_math_symbol_and_operator_registry_elaborates_cleanly() {
    for &(ident, command) in EXPECTED_MATH_IDENTS {
        assert_eq!(
            body(&format!("${ident}$")),
            format!("\\(\\{command} \\)\n\\end{{document}}\n"),
            "unexpected mapping for {ident}"
        );
    }

    for unsupported in ["$a mid b$", "$max(a, b)$"] {
        assert_eq!(
            to_latex(unsupported).expect_err(unsupported).kind(),
            ErrorKind::UnsupportedSyntax
        );
    }
}
