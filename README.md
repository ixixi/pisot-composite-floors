# Composite integer parts of Pisot powers with dominant nonreal conjugates

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

## Can the integer parts stay prime under repeated cubing?

Start with the positive root $a$ of $X^d-2AX^{d-1}-A$, where $d\ge 3$ and $A\ge 2$ are integers. Cube $a$ repeatedly, keeping the full value at each step. After $j$ cubings, compare the floor with a growing power of $A$.

$$
F_j=\lfloor a^{3^j}\rfloor,\qquad M_j=A^{\lfloor 3^j/d\rfloor}.
$$

For all sufficiently large $j$, either $F_j$ or $F_j+1$ is divisible by $M_j$. **Each possibility occurs infinitely often.** The first possibility alone gives infinitely many composite floors, since $M_j$ itself is eventually composite. See [Corollary 5.1, p. 6](paper/main.pdf#page=6).

**Lean 4 formalization.** Every theorem, lemma and corollary in this paper has a Lean proof. This includes both progression tests and Corollary 5.1 for all $A\ge 1$. The proofs assume no unproved external theorem. Their transitive axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The [audit of 56 declarations](checks/Verify.lean) also covers the four worked examples.

## Why the sign of the trace error matters

A **Pisot number** $a$ is a real algebraic integer greater than one whose other conjugates over $\mathbb{Q}$ all have modulus less than one. Call these other conjugates *proper*. For any Pisot number, the integer trace $t_j=\sum_x x^{3^j}$, summed over all conjugates including $a$, satisfies $t_j-a^{3^j}\to 0$. Eventually the floor is either $t_j$ or $t_j-1$.

[Theorem 1.1, p. 1](paper/main.pdf#page=1) ([Lean proof](PisotFloors/Main.lean)). If some nonreal conjugate has largest modulus among the proper conjugates, then $F_j$ is composite for infinitely many positive integers $j$. Smaller real conjugates are allowed. The theorem gives no density or arithmetic progression of indices.

If all sufficiently late floors were prime, a congruence argument modulo $9$ would force $t_j-F_j$ to stabilize. Yet the dominant pair makes the trace error change sign infinitely often. In higher degree, the smaller conjugates might mask a sign change of the leading pair. [Sections 2–3](paper/main.pdf#page=2) use the triple-angle recurrence to find oscillations large enough to determine the sign of the full error.

[Lavi, Theorem 1.3](https://hexagonmath.org/pdf/2611.01289v1#page=2) proves the case of a cubic Pisot number with a nonreal pair. The theorem here has no degree bound. The totally real case of [Saito, Problem 1.1](https://arxiv.org/pdf/2504.14968v1#page=1) lies outside its hypotheses.

## Two residues with growing modulus

[Theorem 1.2, p. 2](paper/main.pdf#page=2) ([Lean proofs](PisotFloors/Family.lean)). Suppose a Pisot number $a$ of degree $d$ has minimal polynomial $X^d-A R(X)$ with $A\ge 2$ an integer and $R\in\mathbb{Z}[X]$. Then $M_j\mid t_j$ for every $j\ge0$. Indeed, each conjugate $x$ satisfies $x^d=A R(x)$, so $t_j/M_j$ is a rational algebraic integer.

Under the dominance hypothesis of Theorem 1.1, the residues $0$ and $-1$ modulo $M_j$ exhaust all sufficiently late floors and each recurs infinitely often. The declarations `Pisot.power_dvd_trace`, `Pisot.trace_choices` and `Pisot.power_choices` prove divisibility, oscillation and the resulting congruences.

## Composite floors on an arithmetic progression

**Theorem 4.1** ([`pisot_progression_criterion`](PisotFloors/Criterion.lean)). Let $a$ be any Pisot number. Set $c_j=1-(t_j\bmod 2)$. Then $t_j-c_j$ is the odd member of $\lbrace t_j,t_j-1\rbrace$. The limit $\tau=\lim_j t_j$ exists in the 3-adic integers and depends only on the minimal polynomial modulo 3.

A **composite progression** has $F_{j+Lr}$ composite for all sufficiently large $r$, with fixed positive integers $j,L$. If no such progression exists, there are fixed $h\in\lbrace 0,1\rbrace$ and $e\in\lbrace -1,1\rbrace$ such that

$$
c_j=h\quad\text{for all sufficiently large }j,\qquad \tau=h+e.
$$

If the floors are eventually prime, then $F_j=t_j-h$ eventually. The distinction between this correction and the parity choice matters when the floor is even.

**Corollary 4.2** gives two sufficient conditions for a composite progression. The first is $t_1\bmod 9\in\lbrace 3,4,5,6,7\rbrace$. The second applies when a unique real proper conjugate $b$ dominates all the others. It requires $\tau-\mathbf 1_{b>0}\notin\lbrace -1,1\rbrace$. The declarations are `Pisot.progression_mod_nine` and `Pisot.progression_real`.

## Applications

The statements below include the existence of the Pisot root and the identification of its minimal polynomial. All declaration names are relative to `PisotFloors`.

| Polynomial | Lean declarations | Conclusion |
|---|---|---|
| $X^3-3X^2+1$ | [`totally_real_cubic`, `cubic_conjugates`](PisotFloors/Cubics.lean) | All roots are real and $t_1=24$ gives a composite progression. |
| $X^3-BX^2+2$, $B\ge8$, $B\equiv2\pmod6$ | [`cubic_mod_twenty_seven`, `cubic_parity`](PisotFloors/Cubics.lean) | The first trace is 2 modulo 9. The next is 20 modulo 27, which gives a composite progression. |
| $X^d-\sum_{i=0}^{d-1}X^i$, $d\ge3$ | [`multinacci`](PisotFloors/Multinacci.lean) | $t_1=7$ gives a composite progression in every degree in the family. |
| $X^4-2X^3-X-1$ | [`parity_obstruction`, `quartic_conjugates`](PisotFloors/Quartic.lean) | $\tau=2$ and $c_j=0$ for $j\ge1$ give a composite progression. The nonreal pair dominates. |
| $X^d-2AX^{d-1}-A$, $d\ge3$, $A\ge1$ integral | [`sparse_family`, `sparse_avoidance`](PisotFloors/Family.lean) | Corollary 5.1 gives nonreal dominance and infinitely many composite floors for every positive $A$. Both congruences of Theorem 1.2 recur for $A\ge2$. |

In the last family, $2\mid A$ gives infinitely many even composite floors, although $c_j=1$ and the odd candidate avoids every prime divisor of $A$ for all $j\ge0$. Independently, $3\mid A$ gives $\tau=0$. Choosing $A$ divisible by six and by every prime in a prescribed finite set gives simultaneous avoidance for the odd candidate.

## Reading the proofs

The declaration for Theorem 1.1 is `PisotFloors.pisot_composite`. Its only assumptions are the four stated conditions. The [audit](checks/axioms.txt) includes the definition of `IsConjRoot` and the exact type. All the exponents are natural numbers.

| File | Step |
|---|---|
| [TraceFloor](PisotFloors/TraceFloor.lean) | An integer trace within one of the power leaves two possible floors. Only one is odd. |
| Lemma 2.1 · [TraceModNine](PisotFloors/TraceModNine.lean) | An identity for two successive cubings gives a constant trace modulo 9 from the first step. |
| Lemma 2.2 · [Reduction](PisotFloors/Reduction.lean), [Period](PisotFloors/Period.lean) and [Progressions](PisotFloors/Progressions.lean) | Reduce at a prime of the splitting field and synchronize the exponents for two moduli along an arithmetic progression. |
| Lemma 2.3 · [Trace](PisotFloors/Trace.lean), [CompositeOften](PisotFloors/CompositeOften.lean) and [Criterion](PisotFloors/Criterion.lean) | Eventual prime floors must be congruent to $\pm1$ modulo 9. This forces the same correction at every late step. |
| Lemma 3.1 · [Conjugates](PisotFloors/Conjugates.lean) | A Galois automorphism and the integer norm separate each nonreal conjugate pair in modulus from all other conjugates. |
| Lemma 3.2 · [Dynamics](PisotFloors/Dynamics.lean) and [Dominance](PisotFloors/Dominance.lean) | Under cubing, the normalized real parts exceed $1/16$ and fall below $-1/16$ arbitrarily late. This suffices for both signs of the full trace error. |
| [Orbit](PisotFloors/Orbit.lean) and [Main](PisotFloors/Main.lean) | Identify the splitting field roots in the complex plane, prove that the integer trace equals the exact sum and deduce Theorem 1.1. |
| [CubeLift](PisotFloors/CubeLift.lean), [PadicTrace](PisotFloors/PadicTrace.lean) and [TraceModel](PisotFloors/TraceModel.lean) | Cubing the roots gains one power of 3 in a coefficient congruence. Root multisets allow lifts with repeated roots. |
| [Progressions](PisotFloors/Progressions.lean) and [Criterion](PisotFloors/Criterion.lean) | Simultaneous returns modulo 2 and a prime divisor of the odd candidate yield Theorem 4.1 and both tests. |
| [RootTest](PisotFloors/RootTest.lean), [Newton](PisotFloors/Newton.lean) and [SparseRoots](PisotFloors/SparseRoots.lean) | Prove the dichotomy for proper conjugates, identify minimal polynomials and compute traces for the applications. |

## Reproduce the checks

Use Git and elan with the included toolchain (Lean 4.35.0) and manifest. The [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies are pinned.

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Verify.lean > audit.txt
diff -u checks/axioms.txt audit.txt
```

The expected diff is empty. [Verify.lean](checks/Verify.lean) also checks the expanded conclusions of Theorem 4.1 and Corollaries 4.2 and 5.1. The library and its default build contain no proof placeholders.

The [Comparator configuration](comparator.json) checks `PisotFloors.pisot_composite` (Theorem 1.1) and `PisotFloors.growing_moduli` (the two recurring residues in Theorem 1.2). The separate [statements](PisotReview/Challenge.lean) import only mathlib and have two intentional proof placeholders. The [solution](PisotReview/Solution.lean) never imports the statement file. The divisibility of the trace in Theorem 1.2 is proved separately by [`Pisot.power_dvd_trace`](PisotFloors/Family.lean) without the dominance hypothesis.

After the build, run the optional comparison on Linux with bubblewrap.

```bash
lake build PisotReview.Challenge PisotReview.Solution
lake comparator
```

The [earlier replay record](checks/replay.txt) documents the original comparison of Theorem 1.1 and the separate extended proof export.

## Provenance

OpenAI Codex (GPT-6) developed this formalization from a supplied research proposal. The proof uses a finite congruence and an elementary estimate for the triple-angle recurrence. No independent human review or claim of priority is implied.

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584564) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
