mod support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use asciidoc_html5::convert;
use kalos::ASCIIDOC_FILTER;
use support::{TempDir, pandoc_test_enabled};

fn run_pandoc(args: &[&str]) -> Output {
    Command::new("pandoc")
        .args(args)
        .output()
        .expect("pandoc is required to test the document boundary")
}

fn run_asciidoctor(input: &Path) -> Output {
    Command::new("ruby")
        .args([
            "-rasciidoctor",
            "-e",
            "print Asciidoctor.convert_file(ARGV.fetch(0), safe: :secure, header_footer: false, to_file: false)",
            "--",
        ])
        .arg(input)
        .output()
        .expect("Asciidoctor is required to test rendered AsciiDoc")
}

fn asciidoctor_test_enabled() -> bool {
    let available = Command::new("ruby")
        .args(["-rasciidoctor", "-e", "exit 0"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());

    if available {
        return true;
    }
    assert!(
        std::env::var_os("CI").is_none(),
        "Asciidoctor is required for AsciiDoc rendering tests in CI"
    );

    eprintln!("skipping Asciidoctor rendering test: the Ruby gem is unavailable");
    false
}

fn assert_source_links(renderer: &str, html: &str) {
    let hrefs = [
        "href=\"https://example.test/a?utm_medium=m#part\"",
        "href=\"https://example.test/b?x=1&amp;y=2#frag\"",
        "href=\"https://example.test/c#frag\"",
        "href=\"https://example.test/d?x=1\"",
        "href=\"https://example.test/e?utm_source_extra=keep&amp;x=1\"",
    ];
    let mut previous_position = None;
    for href in hrefs {
        let Some(position) = html.find(href) else {
            panic!("{renderer} output is missing {href}:\n{html}");
        };
        if let Some(previous) = previous_position {
            assert!(
                position > previous,
                "source order changed in {renderer} output:\n{html}"
            );
        }
        previous_position = Some(position);
    }
    assert!(html.contains("[1] [6] <a href="), "{renderer}:\n{html}");
    assert_eq!(
        html.matches("href=\"https://example.test/a?").count(),
        1,
        "{renderer}:\n{html}"
    );
    assert!(html.contains("javascript:alert(1)"), "{renderer}:\n{html}");
    assert!(!html.contains("href=\"javascript:"), "{renderer}:\n{html}");
}

#[test]
fn docx_list_artifacts_are_normalized_before_writing() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList [[Plain [Str "Theorem"]]]
, BulletList [[CodeBlock ("",[],[]) "formula"]]
, OrderedList (1,Decimal,Period)
    [[Plain [Str "Example"],
      OrderedList (1,Decimal,Period) [[Plain [Str "Nested"]]]]]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    assert_eq!(body.matches("* Theorem").count(), 1);
    assert!(body.contains("* Theorem\n+\n....\nformula\n...."));
    assert!(!body.contains("{blank}"));
    assert_eq!(body.matches("[arabic]").count(), 1);
    assert!(body.contains("[arabic]\n.. Nested"));

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let reparsed = run_pandoc(&[
        "--from=asciidoc",
        "--to=native",
        output_path.to_str().expect("UTF-8 output path"),
    ]);
    assert!(
        reparsed.status.success(),
        "{}",
        String::from_utf8_lossy(&reparsed.stderr)
    );
    let ast = String::from_utf8(reparsed.stdout).expect("Pandoc emits UTF-8");
    assert!(
        ast.contains("BulletList\n    [ [ Para [ Str \"Theorem\" ]\n      , CodeBlock"),
        "{ast}"
    );
}

#[test]
fn sibling_list_kinds_remain_siblings_in_both_renderers() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ OrderedList (1,Decimal,Period) [[Plain [Str "Ordered"]]]
, Para [Space]
, BulletList [[Plain [Str "Unordered"]]]
, RawBlock (Format "latex") "discarded"
, DefinitionList [([Str "Term"], [[Para [Str "Definition"]]])]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");
    assert_eq!(body.matches("\n//\n").count(), 2, "{body}");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    let rust_html = convert(&body);
    assert_eq!(asciidoctor_html.trim_end(), rust_html.trim_end());

    let ordered_end = rust_html.find("</ol>\n</div>").expect("ordered list end");
    let unordered_start = rust_html
        .find("<div class=\"ulist\">")
        .expect("unordered list");
    let unordered_end = rust_html[unordered_start..]
        .find("</ul>\n</div>")
        .map(|offset| unordered_start + offset)
        .expect("unordered list end");
    let description_start = rust_html
        .find("<div class=\"dlist\">")
        .expect("description list");
    assert!(ordered_end < unordered_start);
    assert!(unordered_end < description_start);
    assert!(rust_html.contains("<dt class=\"hdlist1\">Term</dt>"));
}

#[test]
fn identified_empty_divs_remain_visible_between_lists() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList [[Plain [Str "One"]]]
, Div ("anchor",[],[]) []
, OrderedList (1,Decimal,Period) [[Plain [Str "Two"]]]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");
    assert!(body.contains("[[anchor]]"), "{body}");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    let rust_html = convert(&body);
    assert_eq!(asciidoctor_html.trim_end(), rust_html.trim_end());
    assert!(rust_html.contains("<div id=\"anchor\" class=\"olist arabic\">"));
}

#[test]
fn writer_visible_empty_blocks_are_preserved_between_lists() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList [[Plain [Str "One"]]]
, BlockQuote []
, OrderedList (1,Decimal,Period) [[Plain [Str "Two"]]]
, LineBlock []
, DefinitionList [([Str "Term"], [[Para [Str "Definition"]]])]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");
    assert!(body.contains("____\n____"), "{body}");
    assert!(body.contains("[verse]\n--\n--"), "{body}");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    let rust_html = convert(&body);
    for (renderer, html) in [
        ("Asciidoctor", asciidoctor_html.as_str()),
        ("Rust", rust_html.as_str()),
    ] {
        assert!(html.contains("<div class=\"quoteblock\">"), "{renderer}");
        assert!(html.contains("<div class=\"verseblock\">"), "{renderer}");
        assert!(html.contains("<div class=\"dlist\">"), "{renderer}");
    }
}

#[test]
fn nested_sibling_lists_fail_closed() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList
    [ [ Plain [ Str "Outer" ]
      , BulletList
          [[Plain [Str "Inner"], CodeBlock ("",[],[]) "--"]]
      , Para [Space]
      , OrderedList (1,Decimal,Period) [[Plain [Str "Sibling"]]]
      ]
    ]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(!output.status.success(), "nested sibling lists converted");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(
            "adjacent sibling lists outside the document root cannot be represented safely"
        ),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn container_wrapped_sibling_lists_fail_closed() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList
    [ [ Plain [ Str "Outer" ]
      , Div ("",[],[])
          [ BulletList [[Plain [Str "Inner"]]]
          , Para [Space]
          , OrderedList (1,Decimal,Period) [[Plain [Str "Sibling"]]]
          ]
      ]
    ]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        !output.status.success(),
        "container-wrapped sibling lists converted"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(
            "adjacent sibling lists outside the document root cannot be represented safely"
        ),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn nested_single_list_preserves_delimiter_like_code() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList
    [ [ Plain [ Str "Outer" ]
      , BulletList
          [[Plain [Str "Inner"], CodeBlock ("",[],[]) "--"]]
      ]
    ]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    let rust_html = convert(&body);
    assert_eq!(asciidoctor_html.trim_end(), rust_html.trim_end());
    assert!(rust_html.contains("<pre>--</pre>"));
}

#[test]
fn list_normalization_observes_the_selected_heading_profile() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ BulletList
    [ [ Plain [ Str "Outer" ]
      , BulletList
          [ [ Plain [ Str "Inner" ]
            , Header 1 ("nested-heading",[],[]) [Str "Nested heading"]
            ]
          ]
      ]
    ]
]"#,
    )
    .expect("write native fixture");

    let embedded = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        "--metadata=kalos-asciidoc-profile:embedded",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        embedded.status.success(),
        "{}",
        String::from_utf8_lossy(&embedded.stderr)
    );
    let embedded_body = String::from_utf8(embedded.stdout).expect("Pandoc emits UTF-8");
    assert!(
        embedded_body.contains("=== Nested heading"),
        "{embedded_body}"
    );

    let standalone = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        "--standalone",
        "--metadata=kalos-asciidoc-profile:standalone",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        standalone.status.success(),
        "{}",
        String::from_utf8_lossy(&standalone.stderr)
    );
    let standalone_body = String::from_utf8(standalone.stdout).expect("Pandoc emits UTF-8");
    assert!(
        standalone_body.contains("Nested heading"),
        "{standalone_body}"
    );
    assert!(
        !standalone_body.contains("== Nested heading"),
        "{standalone_body}"
    );
}

#[test]
fn pandoc_generated_constructs_match_asciidoctor() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let markdown = temp.path().join("input.md");
    let docx = temp.path().join("input.docx");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &markdown,
        r#"# Broad document

Lead with **bold**, *emphasis*, `code`, [link](https://example.test/a?x=1&y=2), and footnote.[^1]

## Section

> Quoted paragraph.

1. First
2. Second
   - nested bullet

Term
: Definition

| Name | Value |
|---|---:|
| Alpha | 42 |

```rust
fn main() { println!("hi"); }
```

[^1]: Footnote body.
"#,
    )
    .expect("write markdown fixture");

    let generated = run_pandoc(&[
        "--from=markdown",
        "--to=docx",
        "--output",
        docx.to_str().expect("UTF-8 fixture path"),
        markdown.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    let output = run_pandoc(&[
        "--from=docx",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        docx.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    let rust_html = convert(&body);
    assert_eq!(asciidoctor_html.trim_end(), rust_html.trim_end());
    for class in [
        "quoteblock",
        "dlist",
        "tableblock",
        "literalblock",
        "footnote",
    ] {
        assert!(rust_html.contains(&format!("class=\"{class}")), "{class}");
    }
}

#[test]
fn unsupported_commands_remain_native_math() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.md");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r"Inline $\operatorname{Var}(Y)$, $\unknown{bound}$, ${a+b}^{2}$, and $\left]0,1\right[$.

$$
\overset{iid}{\sim}
$$
",
    )
    .expect("write markdown");

    let output = run_pandoc(&[
        "--from=markdown",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    assert!(body.contains(r"latexmath:[\operatorname{Var}(Y)]"));
    assert!(body.contains(r"latexmath:[\unknown{bound}]"));
    assert!(body.contains(r"latexmath:[{a+b}^{2}]"));
    assert!(body.contains("[latexmath]\n++++\n\\left]0,1\\right[\n++++"));
    assert!(body.contains("[latexmath]\n++++"));
    assert!(body.contains(r"\overset{iid}{\sim}"));
    assert!(!body.contains("operatornameVar"));
    assert!(!body.contains("unknownbound"));
    assert!(!body.contains("oversetiid"));
    assert!(!String::from_utf8_lossy(&output.stderr).contains("literal $...$ text"));

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let reparsed = run_pandoc(&[
        "--from=asciidoc",
        "--to=native",
        output_path.to_str().expect("UTF-8 output path"),
    ]);
    assert!(
        reparsed.status.success(),
        "{}",
        String::from_utf8_lossy(&reparsed.stderr)
    );
    let ast = String::from_utf8(reparsed.stdout).expect("Pandoc emits UTF-8");
    assert!(ast.contains("Math DisplayMath \"\\\\left]0,1\\\\right[\\n\""));
}

#[test]
fn readable_math_is_escaped_as_asciidoc_text() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.md");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(&input, "* $\\lbrack x\\rbrack$ theorem\n* $x_i + y_j$\n").expect("write markdown");

    let output = run_pandoc(&[
        "--from=markdown",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    assert!(body.contains("* ++[++x++]++ theorem"), "{body}");
    assert!(body.contains("* x++_++i {plus} y++_++j"), "{body}");
    assert!(!body.contains("* [x] theorem"), "{body}");
}

#[test]
fn delimiter_sensitive_math_in_unsplittable_context_fails_closed() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    let cases = [
        ("formatting", r"*nested $\left]0,1\right[$*"),
        ("header", "# Range $\\left]0,1\\right[$"),
        (
            "definition",
            "Range $\\left]0,1\\right[$\n: An open interval.",
        ),
    ];

    for (name, source) in cases {
        let input = temp.path().join(format!("{name}.md"));
        fs::write(&input, source).expect("write markdown");
        let output = run_pandoc(&[
            "--from=markdown",
            "--to=asciidoc",
            &format!("--lua-filter={}", filter.display()),
            input.to_str().expect("UTF-8 fixture path"),
        ]);

        assert!(!output.status.success(), "{name} unexpectedly converted");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(
                "delimiter-sensitive math requires a block-capable Para or Plain container"
            ),
            "missing diagnostic for {name}"
        );
    }
}

#[test]
fn sources_preserve_query_data_and_form_structural_asciidoc() {
    if !pandoc_test_enabled() || !asciidoctor_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.md");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r"[[1]](https://example.test/a?utm_source=drop&utm_medium=m#part)
[[2]](https://example.test/b?x=1&utm_source=drop&y=2#frag)
[[3]](https://example.test/c?utm_source=drop#frag)
[[4]](https://example.test/d?x=1&utm_source=drop)
[[5]](https://example.test/e?utm_source_extra=keep&x=1)
[[6]](https://example.test/a?utm_source=other&utm_medium=m#part)
[[1]](https://example.test/a?utm_source=drop&utm_medium=m#part)
[[7]](javascript:alert(1))
",
    )
    .expect("write markdown");

    let output = run_pandoc(&[
        "--from=markdown",
        "--to=asciidoc",
        "--wrap=none",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).expect("Pandoc emits UTF-8");

    assert!(!body.contains("utm_source=drop"), "{body}");
    assert!(!body.contains("utm_source=other"), "{body}");
    assert_eq!(body.matches("https://example.test/a?").count(), 1, "{body}");
    assert!(body.contains("\n=== Sources\n"), "{body}");

    let output_path = temp.path().join("output.adoc");
    fs::write(&output_path, &body).expect("write AsciiDoc output");
    let reparsed = run_pandoc(&[
        "--from=asciidoc",
        "--to=native",
        output_path.to_str().expect("UTF-8 output path"),
    ]);
    assert!(
        reparsed.status.success(),
        "{}",
        String::from_utf8_lossy(&reparsed.stderr)
    );
    let ast = String::from_utf8(reparsed.stdout).expect("Pandoc emits UTF-8");
    assert!(ast.contains("Header "), "{ast}");
    assert!(ast.contains("Str \"Sources\""), "{ast}");
    assert!(ast.contains("BulletList"), "{ast}");

    let rendered = run_asciidoctor(&output_path);
    assert!(
        rendered.status.success(),
        "{}",
        String::from_utf8_lossy(&rendered.stderr)
    );
    let asciidoctor_html = String::from_utf8(rendered.stdout).expect("Asciidoctor emits UTF-8");
    assert_source_links("Asciidoctor", &asciidoctor_html);
    assert_source_links("Rust renderer", &convert(&body));
}

#[test]
fn source_targets_with_controls_fail_closed() {
    if !pandoc_test_enabled() {
        return;
    }
    let temp = TempDir::new();
    let filter = temp.path().join("asciidoc.lua");
    let input = temp.path().join("input.native");
    fs::write(&filter, ASCIIDOC_FILTER).expect("write filter");
    fs::write(
        &input,
        r#"[ Para
    [ Link
        ( "" , [] , [] )
        [ Str "[1]" ]
        ( "https://example.test/source\n== Injected" , "" )
    ]
]"#,
    )
    .expect("write native fixture");

    let output = run_pandoc(&[
        "--from=native",
        "--to=asciidoc",
        &format!("--lua-filter={}", filter.display()),
        input.to_str().expect("UTF-8 fixture path"),
    ]);
    assert!(!output.status.success(), "control-bearing target converted");
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("source target [1] contains an ASCII control character"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
