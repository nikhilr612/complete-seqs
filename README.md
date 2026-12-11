# complete-seqs

A formalization of complete natural number sequences in [Lean 4](https://lean-lang.org),
without mathlib. This is a learning project.

## Complete sequences

A sequence of natural numbers is *complete* if every natural number is a sum of
terms of the sequence, using each term at most once.

For example, the powers of two (1, 2, 4, 8, …) are complete: that is binary
notation. The even numbers (2, 4, 6, …) are not, since no odd number is a sum
of them.

## Roadmap

The plan is to build up to Brown's criterion, which characterizes complete
sequences, by studying algorithms for finding such sums.

- [ ] Define complete sequences
- [ ] Study the greedy algorithm
- [ ] Prove Brown's criterion

## Building

Install [elan](https://github.com/leanprover/elan), which fetches the Lean
version pinned in `lean-toolchain`. Then run:

```sh
lake build
```

## License

[Apache-2.0](LICENSE)
