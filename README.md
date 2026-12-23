# Composite integer parts of Pisot powers with dominant nonreal conjugates

**Theorem** ([Lean statement and proof](PisotFloors/Main.lean)). Let $a>1$ be a real algebraic integer. Suppose that all its other conjugates over $\mathbb Q$ have modulus less than one, and that some nonreal conjugate attains the largest modulus among them. Then

$$
\left\{j\ge1 : \left\lfloor a^{3^j}\right\rfloor \text{ is composite}\right\}
\quad\text{is infinite.}
$$

A composite integer is greater than one and is not prime. The assumption singles out the largest modulus among **proper** conjugates. Smaller real conjugates are allowed. The conclusion gives no density or arithmetic progression of indices.

[Lavi, Theorem 1.3](https://hexagonmath.org/pdf/2611.01289v1#page=2) proves the case of a cubic Pisot number with a nonreal pair. The theorem here has no degree bound. The totally real case of [Saito, Problem 1.1](https://arxiv.org/pdf/2504.14968v1#page=1) lies outside its hypotheses.

## Reading the proof

The main declaration is `PisotFloors.pisot_composite`. Its only assumptions are the four stated conditions. The [audit](checks/axioms.txt) includes the definition of `IsConjRoot` and the exact type. All the exponents are natural numbers.

| File | Step |
|---|---|
| [TraceFloor](PisotFloors/TraceFloor.lean) | An integer trace within one of the power leaves two possible floors. Only one is odd. |
| [TraceModNine](PisotFloors/TraceModNine.lean) | An identity for two successive cubings gives a constant trace modulo 9 from the first step. |
| [Reduction](PisotFloors/Reduction.lean) and [Period](PisotFloors/Period.lean) | Reduce at a prime of the splitting field and synchronize the exponents for two moduli. |
| [Trace](PisotFloors/Trace.lean) and [CompositeOften](PisotFloors/CompositeOften.lean) | Eventual prime floors must be congruent to $\pm1$ modulo 9. This forces the same correction at every late step. |
| [Conjugates](PisotFloors/Conjugates.lean) | A Galois automorphism and the integer norm separate the largest pair from the other proper conjugates. |
| [Dynamics](PisotFloors/Dynamics.lean) and [Dominance](PisotFloors/Dominance.lean) | Under cubing, the normalized real parts exceed $1/16$ and fall below $-1/16$ arbitrarily late. This suffices for both signs of the full trace error. |
| [Main](PisotFloors/Main.lean) | Construct the splitting field, identify its roots in the complex plane and combine the arguments. |

## Reproduce the checks

Use Git and elan with the included toolchain (Lean 4.35.0) and manifest. The [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies are pinned.

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Verify.lean > audit.txt
diff -u checks/axioms.txt audit.txt
```

The expected diff is empty. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The library and its default build contain no proof placeholders.

The optional comparison on Linux with bubblewrap uses a [separate statement](PisotReview/Challenge.lean). It has one deliberate placeholder. The solution never imports that module.

```bash
lake build PisotReview.Challenge PisotFloors.Main
lake comparator
```

The [local replay](checks/replay.txt) used separate exports for the two modules. Comparator checked the statement and permitted axioms, the Lean kernel checked the proof, and con-ron checked the exported solution. Export hashes describe this run.

## Provenance

OpenAI Codex (GPT-6) developed this formalization from a supplied research proposal. The proof uses a finite congruence and an elementary estimate for the triple-angle recurrence. No independent human review or claim of priority is implied.
