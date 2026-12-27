# Fixed-density semi-inducibility of all two-coloured stars

[Read the paper](stars.pdf) · [Self-contained LaTeX source](stars.tex)

This anonymous research draft was prepared with AI assistance in the mathematical analysis, writing and checks. It awaits peer review.

## Question and scope

A labelled star has $a$ prescribed red edges and $b$ prescribed blue edges. The leaf pairs are unrestricted. Among red-blue complete graphs with red edge density tending to $\beta$, how large can the limiting fraction of labelled embeddings be?

For all positive integers $a,b$, Theorem 1 reduces this **upper** profile to regular graphs, regular blocks with isolates, complete split graphs with isolates, and their colour reversals. In the sparse range the remaining maximum has one variable. Sections 6–9 study the split-to-clique transition, edit-distance stability, uniqueness of the optimal split proportions, and a uniform expansion of the transition as $a$ grows. The paper makes no general claim about the lower profile or exact optimisers at finite order.

## Relation to earlier work

- [Basit, Granet, Horsley, Kündgen and Staden](https://arxiv.org/abs/2501.09842) introduced semi-inducibility.
- [Balogh, Lidický, Mubayi, Pfender and Volec](https://arxiv.org/abs/2601.03433) posed Question 3 on page 6. Section 7 already presents the candidate families and their optimisation problems. It proves the upper profile for $(a,b)=(2,1)$ at $\beta\ge1/4$.
- [Deng and Hou](https://arxiv.org/abs/2606.23351) established the remaining upper profile and the switching point for $(2,1)$ in Proposition 1.2 and Theorem 1.4. They also determined the lower profile in that case.
- [Reiher and Wagner](https://arxiv.org/abs/1708.01822) studied monochromatic stars at fixed edge density using graphons.

The draft addresses the general upper-profile question. It claims no priority for the candidate constructions, the four-vertex profile, or independent work outside these references.

## Reproduction

The source contains both figures, all supplementary arguments and the bibliography. It needs no generated data files. With Tectonic and the required TeX packages already cached, run

```sh
tectonic --only-cached stars.tex
```

The supplied PDF was built with Tectonic 0.17.0. A standard LaTeX distribution with the packages listed at the top of the source can also be used.

### Symbolic checks

Run [check_identities.py](check_identities.py) with Python 3 and SymPy. The tested SymPy version is 1.12.

```sh
python3 -B check_identities.py
```

The script runs 55 exact checks. These include the area-preserving variations, curvature constants, the rescaled second derivative in Section 8, the four-vertex resultant and root count, and the coefficients of the uniform first correction. An unsuccessful equality or inequality raises an exception.

The script also checks 22,083 graphical degree lists through order 10, for all 25 pairs with $1\le a,b\le5$. It compares each step graphon's objective with a feasible construction of the same density. The 552,075 comparisons use rational arithmetic and an exact sign test for the clique value. This test concerns graphon degrees $d_i/N$ and density $\sum_i d_i/N^2$. It gives no finite-order bound for injective counts.

### Lean checks

[StarChecks.lean](StarChecks.lean) uses Lean 4.24.0 and [Mathlib at commit f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). From a project with that toolchain and Mathlib available, place the file in the project root and run

```sh
lake env lean -j1 -DwarningAsError=true StarChecks.lean
```

The three printed declarations are `StarCurvature.factored_gap`, `StarCurvature.last_step_positive` and `SplitSign.score_sign`. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

These formal proofs cover the factored curvature estimate used in Section 5, the last-step sign under its scalar hypotheses, and positivity of the rescaled expression in Section 8. The graphon arguments, passage to finite graphs, global optimisation and uniform error bounds still require mathematical review. The paper can be read independently of both check files.

