# Tier-S Batch 1

This bundle assembles six standalone proofs from this repository. Comparator checks 13 theorems and 21 definitions. Each row links the proof at the assembly commit to its upstream statement.

| Standalone proof | Upstream statement |
|---|---|
| [proofs/GreensOpenProblems/Green14HunterVDW](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/GreensOpenProblems/Green14HunterVDW) | [FormalConjectures/GreensOpenProblems/14.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/GreensOpenProblems/14.lean) |
| [proofs/Kourovka/Kourovka16_22](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/Kourovka/Kourovka16_22) | [FormalConjectures/Kourovka/16_22.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/Kourovka/16_22.lean) |
| [proofs/WrittenOnTheWallII/GraphConjecture184](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/WrittenOnTheWallII/GraphConjecture184) | [FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean) |
| [proofs/Arxiv/MargulisHuangShi](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/Arxiv/MargulisHuangShi) | [FormalConjectures/Arxiv/2504.17644/Margulis.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/Arxiv/2504.17644/Margulis.lean) |
| [proofs/Paper/EisenbudGreenHarris](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/Paper/EisenbudGreenHarris) | [FormalConjectures/Paper/EisenbudGreenHarris.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/Paper/EisenbudGreenHarris.lean) |
| [proofs/Wikipedia/TightClosureBrennerMonsky](https://github.com/shaivsaga/formal-conjectures-proofs/tree/0823b87fb609a4f9e55240d69c5fc28d2fc69fd0/proofs/Wikipedia/TightClosureBrennerMonsky) | [FormalConjectures/Wikipedia/TightClosure.lean](https://github.com/google-deepmind/formal-conjectures/blob/3a717b71b67443671ba09d555b9dbf2a22bcc1ea/FormalConjectures/Wikipedia/TightClosure.lean) |

## Authorship and review

AI agents searched for proofs, drafted proof strategies and Lean tactics, ported modules to Lean v4.35.0 and drafted metadata.

Markus Pattung selected the targets, compared statements with upstream, audited proof structure, hypotheses and scope, ran and reviewed verification with Lean default, con-ron and nanoda, and checked citations and provenance.

## What Comparator checks

### Green’s Problem 14

Let $W(k,r)$ be the least $N$ for which every two-colouring of $[1,N]$ contains a length-$k$ arithmetic progression in the first colour or a length-$r$ progression in the second. All bounds below concern natural $r$ tending to infinity. In items 1–4 the displayed function is $O(W(3,r))$. Each of the first two statements allows its own positive constant $c$ and real function $o(r)$ tending to zero.

1. **Hunter** gives $\exp(c(\log r)^{2-o(r)})$.
2. **Green** gives $\exp(c(\log r)^{4/3-o(r)})$.
3. **Brown–Landman–Robertson** gives $r^{2-1/\log\log r}$.
4. **Li–Shu** gives $(r/\log r)^2$.
5. **Quadratic** rules out $W(3,r)=O(r^2)$.
6. **Polynomial for k = 3** rules out $W(3,r)=O(r^d)$ for every natural $d$.
7. **Polynomial** negates the claim that every $k\ge4$ admits such a natural exponent $d$, possibly depending on $k$.

[Haitao Cao, *An improved lower bound for the van der Waerden number w(3,k)* (25 September 2026)](https://arxiv.org/abs/2609.31798v1) uses boxes whose side lengths are independent of dimension. [The finite construction](TierSBatch1/Green14HunterVDW.lean#L49-L70) uses a fixed number of grid cells per coordinate for a rotation modulo a prime. It greedily selects cells and translates of a Behrend set to hit every long progression while excluding three-term progressions in the selected colour.

The private lemma [lower](TierSBatch1/Green14HunterVDW.lean#L701) proves $W(m,r)\ge\exp((\log r)^2/10^6)$ eventually for each $m\ge3$. This stronger estimate lets the Hunter proof take $o(r)=0$. Comparator selects only the seven consequences above.

### The other six theorems

8. **Kourovka 16.22, Suslin variant.** For every $n\ge3$, elementary transvections generate the special linear group over the integer Laurent polynomials $\mathbb Z[x,x^{-1}]$. The bundle uses the namespace `Kourovka.Problem16_22` for upstream `Kourovka.«16.22»`.
9. **Written on the Wall II, Conjecture 184.** For a finite connected simple graph $G$ with more than one vertex, form $H$ by joining distinct vertices at distance at most two. The conjecture bounds the maximum degree of $H$ plus twice the mean distance from a peripheral vertex of $H$ to another vertex by the maximum leaf count of a spanning tree of $G$ plus the largest order of an induced bipartite subgraph of $G$. The mean averages uniformly over all vertices of eccentricity equal to the diameter and all other destinations. A 15-vertex graph fully disproves the inequality. It is distinct from and smaller than [Calzavara’s 17-vertex witness](https://doi.org/10.5281/zenodo.24659187).
10. **[Qianlin Huang and Ronggang Shi, Theorem 1.2](https://arxiv.org/abs/2504.17644v3).** For every finite field $F$ of characteristic **3, 5, 7 or 11**, the diagonal subgroup has an orbit in $\mathrm{SL}_4(F((t^{-1})))/\mathrm{SL}_4(F[t])$ whose closure is compact and which is itself non-closed. The proof adapts the descent in [Li Lai and Johannes Sprang, Proposition 2.3](https://arxiv.org/abs/2606.00633).
11. **Macaulay variant of Eisenbud–Green–Harris.** In a polynomial ring in $n$ variables over any field, every homogeneous ideal has the same Hilbert function as a lexicographic monomial ideal. Here the function counts the dimension of the ideal’s degree-$e$ part in each degree.
12. **Clements–Lindström variant.** In the same setting the homogeneous ideal must also contain the pure powers of the first $c\le n$ variables with nondecreasing natural exponents. Its Hilbert function equals that of a lex ideal plus the ideal generated by those same powers.
13. **Brenner–Monsky.** Tight closure can fail to commute with localization. For some prime $p$, Noetherian domain of characteristic $p$, ideal and multiplicative set avoiding zero, the tight closure of the extended ideal differs from the ideal generated by the image of its tight closure.
