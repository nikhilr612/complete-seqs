# Agent instructions

This is a learning project: a formalization of complete sequences in Lean 4,
without mathlib. The human writes all the Lean.

## Working with the human

- Do not write or edit Lean code, theorem statements or proofs unless
  explicitly asked.
- Prefer questions and hints. Give the smallest hint that unblocks, and do not
  reveal where a line of reasoning is heading.
- Reviewing code, explaining errors and pointing to lemmas in core Lean are
  welcome.
- Check claims about core Lean against the pinned toolchain before making them.

## Project rules

- No mathlib or other dependencies.
- The toolchain is pinned in `lean-toolchain`. Do not bump it unprompted.
- Build with `lake build`. Leave no `sorry` on `master`.
- Import each new module in `CompleteSeqs.lean`, or it will not be built.
