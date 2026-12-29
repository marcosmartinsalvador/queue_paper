# Lean proof of the paper on queue-number, stack-number and treewidth

This Lean proof follows the paper by Marcos Martín Salvador and David R. Wood step by step. It was
produced with Claude Opus 5.6.

The paper has two main theorems. Theorem 1.1: queue-number is not bounded by stack-number.
Theorem 1.3: queue-number is not bounded by any polynomial in treewidth.

**Everything that has a number in Sections 1, 2 and 4 is proved, and so are the known results that
the proofs use** (Lemma 1.4, Theorems 1.5 and 1.6, and the equivalence before
Corollary 1.2, which is Theorem 4 of Katheder, Kaufmann, Pupyrev and Ueckerdt). The lemmas of Section 3 are
steps of the proof. [What is left out](GUIDE.md#not-in-the-lean) is background that no proof uses. Nothing is assumed: only Lean's three standard axioms are used. 4,400 lines, 17 files.

**Read:** [every statement and definition](conjectures/queue_paper/Statement.lean) · [paper to Lean, number by number](GUIDE.md) · [the last step](conjectures/queue_paper/Proof.lean)

A reader has to trust only `Statement.lean`; the computer checks the rest. `Claim`, at its end, puts all the
statements together, and `result` in `Proof.lean` proves it.

## Machine check

The checker, [`tools/check_lean.sh`](tools/check_lean.sh), printed on 27 December 2026:

```
ACCEPTED  slug=queue_paper  result : Claim  (Claim as defined in conjectures/queue_paper/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 33ef8842a0b928d7   proof sha256: 3eef3c5bcabe5b79   files:Statement Layout Section2 Construction Section3 Lemma38 Theorem23 Tree Theorem15 Theorem13 HalfSub Theorem16 Lemma14 Mixed Theorem11 Section4 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe
```

A separate Claude session, which did not write the Lean, compared `Statement.lean` with the paper,
statement by statement, and found that they say the same (27 December 2026).

GitHub runs it again whenever these files change, and then a second, independent checker, nanoda.
To run it yourself, in a copy of this repository:

```
./setup.sh                        # Lean 4.36.0 and Mathlib (about 10 GB)
tools/check_lean.sh queue_paper   # should print ACCEPTED
```

## One small difference from the paper

In the paper, the stack-number and the queue-number of a graph with no edges are 0. In the Lean they are 1,
because the number of stacks or queues starts at 1. For every graph with an edge they are the same.

## Related

Earlier proofs and other results of the same project are in
[conjecture-proofs](https://github.com/marcosmartinsalvador/conjecture-proofs).
