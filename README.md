# Square-summable amplitudes and divergent mean squares for clustered frequencies

**Ranbaixin**

For a continuous real function $f$, consider a cosine expansion truncated to frequencies at most $e^T$. Even when this approximation is uniformly accurate throughout $[-T,T]$, square summability of the coefficients and a logarithmic frequency count per unit interval can coexist with

$$
\frac1T\int_0^T f(t)^2\,dt\ \ge\ \frac{T^{1/16}}{128}
$$

for **every sufficiently large real** $T$. The same example has divergent residual mean square against every bounded continuous function. In particular, no fixed trigonometric polynomial approximates it in the Besicovitch mean-square seminorm.

This project proves a variant of the example in [Section 6 of the squarefree mean-square manuscript](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md#6-a-counterexample-for-general-clustered-frequencies). The argument uses real cosines and a different choice of parameters.

## The example

For integer $j\ge 1$, let

$$
C_j=e^{j^2}+4j^4,\quad a_j=j^{-1/4},\quad m_j=j^2,\quad
\lambda_{jr}=C_j+r/j^{12},\quad \mu_{jr}=\lambda_{jr}+j^{-4}
$$

where $0\le r<m_j$. The Lean index is $n=j-1$. Define

$$
P_j(t)=\frac{a_j}{m_j}\sum_{r=0}^{m_j-1}
\left(\cos(\lambda_{jr}t)-\cos(\mu_{jr}t)\right),\qquad
f(t)=\sum_{j\ge1}P_j(t).
$$

The two frequencies of each pair contribute opposite coefficients. The sum of the coefficient squares is $\sum_j 2a_j^2/m_j$. The estimate $|P_j(t)|\le |t|/j^4$ gives convergence on compact intervals, with terms grouped by packet. The two groups within each packet are disjoint and strictly ordered, and successive packets are separated by more than one. A packet with a frequency in $[u,u+1]$ contributes at most $2\log(1+|u|)$ frequencies since $e^{j^2}\le C_j\le u+1$.

Write $f_T$ for the finite sum keeping exactly the individual frequencies at most $e^T$, including any incomplete packet. The sharp cutoff can split at most one packet, whose error is at most $4a_j$. An omitted packet with $C_j>e^T$ satisfies $T<5j^2$, so its error on $[-T,T]$ is at most $5/j^2$. Every fixed packet eventually occurs in full. These estimates give uniform convergence on the expanding intervals.

## Why the mean square diverges

Project onto $\cos(C_jt)$ on $[0,T]$ without normalizing. For $64j^4\le T\le j^{10}/4$, the frequencies $\lambda_{jr}$ remain close enough to $C_j$ to contribute coherently, while the $\mu_{jr}$ are resolved by integration. Product-to-sum and the bound on the integrated cosine give a contribution at least $a_jT/4$ from the entire packet. Packet $k\ne j$ contributes at most $2/k^2$ in absolute value, uniformly in $T$.

Put $N=\lfloor T^{1/8}\rfloor$. For all sufficiently large $T$, each $N<j\le2N$ lies in this coherent range. Let $Q$ be the sum of the $N$ corresponding central cosines and set $b=(16\sqrt[4]{2N})^{-1}$. Then

$$
\int_0^T f Q\ge 3bTN,\qquad \int_0^T Q^2\le 2TN.
$$

The second estimate uses the separation of the centres. Integrating $(f-bQ)^2\ge0$ gives mean square at least $4b^2N=\sqrt{2N}/128$. The proof uses $2N\ge T^{1/8}$ for large $T$.

## Formal statements

The nine targets in [Challenge.lean](Challenge.lean) refer to this same explicit signal. [Solution.lean](Solution.lean) imports Mathlib and supplies the proofs.

| Target in namespace `Clustered` | Content |
|---|---|
| `mean_rate` | The eventual explicit lower bound above |
| `mean_divergence` | The normalized mean square tends to positive infinity |
| `coefficient_square_sum` | Summability of all individual squared cosine coefficients, counted in finite packets |
| `frequency_order` | Strict ordering within each group and separation of groups and packets |
| `packet_convergence` | Summability of the packets at each real argument and continuity of their sum |
| `log_local_count` | A logarithmic bound even when counting entire packets whose pair intervals intersect the window |
| `cutoff_support` | All frequencies outside the finite packet range used by `partialSum` exceed the cutoff |
| `exponential_cutoff` | Uniform approximation on $[-T,T]$ by the exact frequency cutoff |
| `bounded_perturbation` | Divergent residual mean square for every bounded continuous real approximant |

## Relation to existing results

[Ng, Theorem 1.17](https://arxiv.org/pdf/2505.11295#page=12) gives a sufficient condition for Besicovitch almost periodicity. It includes the weighted power bound (1.23) with exponent strictly below two. The present example shows why replacing this power bound by square summability alone can fail. In Ng's normalization the positive-frequency coefficients are half the cosine coefficients. See also [Akbary, Ng and Shahabi, Corollary 1.3](https://arxiv.org/pdf/1306.1657#page=3).

The scope here is a general cosine expansion. The proof does not concern the arithmetic squarefree signal itself. It leaves the Laplace-transform assertions, the optional augmentation of the global frequency count, and existence or nonexistence of a limiting distribution outside the formal claims. It makes no claim to resolve the pointwise question of [Erdős 969](https://www.erdosproblems.com/969).

## Reproduction and attribution

Use Lean 4.35.0 and the locked Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `lake exe cache get`, then `lake build Challenge Solution`. The nine holes in the challenge state the targets for comparison. The solution is self-contained over Mathlib. See [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml).

Ranbaixin maintains the project. OpenAI Codex (GPT-6) developed this variant, wrote the Lean proofs and prepared this exposition. The earlier project manuscript credits OpenAI Codex for the mathematical work. This repository is licensed under [Apache-2.0](LICENSE).

## Reproducing the registered version

[Palomar PALOMAR-2026-12-20-000126, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000126&version=1) records the declarations in the
[comparison configuration](https://github.com/Ranbaixin/clustered-frequencies/blob/6c9be8ae712313baf8051fceb6103fc7256066ce/comparator.json).
Use [this source tree](https://github.com/Ranbaixin/clustered-frequencies/tree/6c9be8ae712313baf8051fceb6103fc7256066ce) with its pinned toolchain and dependencies.
The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-20-000126-v1/d34bc610ee2e417e32820656579b21848ff4f26c43591187c21d369791864b96/mechanical-report.json) applies to this commit.

```sh
git clone https://github.com/Ranbaixin/clustered-frequencies.git
cd clustered-frequencies
git checkout --detach 6c9be8ae712313baf8051fceb6103fc7256066ce
lake build Challenge Solution
```

The build checks the local modules. See the report for the separate statement
comparison and kernel checks. [Citation metadata](CITATION.cff) refers to the
formalization at the pinned commit.
