#![no_std]
#![allow(non_camel_case_types, uncommon_codepoints, mixed_script_confusables)]

#[derive(Clone, Copy)]
pub struct Alpha<'a> {
    pub value: &'a u32,
}

#[derive(Clone, Copy)]
pub struct Beta<'a> {
    pub value: &'a u32,
}

pub enum Shape<'a> {
    Pair(Alpha<'a>, Beta<'a>),
    Empty,
}

// Borrowed payloads lose their source binder names during this extraction.
pub fn inspect(shape: Shape<'_>, x: u32) -> (u32, u32, u32) {
    match shape {
        Shape::Pair(first, second) => (*first.value, *second.value, x),
        Shape::Empty => (x, x, x),
    }
}
