# Isospectral Tetrahedra Are Congruent, in Lean 4

In 1966 Mark Kac asked whether the shape of a drum can be heard: is a plane domain determined by the spectrum of its Dirichlet Laplacian? For plane domains the answer is no (Gordon, Webb and Wolpert, 1992), and for triangles it is yes (Durso, 1988). This repository contains a proof for tetrahedra, written in Lean 4 on the basis of Mathlib.

**Theorem.** Two nondegenerate tetrahedra in three-dimensional Euclidean space with the same Dirichlet spectrum, counted with multiplicity, are congruent. The isometry may reverse the orientation.

```lean
def Claim : Prop :=
  ∀ v w : Fin 4 → E3, AffineIndependent ℝ v → AffineIndependent ℝ w →
    (∀ k : ℕ, 1 ≤ k →
      dirichletEigenvalue (interior (tetra v)) k = dirichletEigenvalue (interior (tetra w)) k) →
    ∃ e : E3 ≃ᵢ E3, e '' tetra v = tetra w

theorem congruent_of_isospectral : Claim
```

The proof has 1,468 modules and about 310,000 lines. The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and the library contains no `sorry`. The same theorem has been proved on [Prove2Me](https://prove2.me/theorems/a3d5b601-9d90-46ae-86e3-c3a258d16f7a), where the proof is divided into 315 smaller theorems with explanations.

The proof, the Lean code and this text were written with large language models under the direction of the author, who works in theoretical computer science and not in spectral geometry. That the theorem is true rests on the formal proof. To check it, read [`ProblemStatement.lean`](HearingTetrahedra/ProblemStatement.lean) and run the check file as described below. Corrections and reuse are welcome.

## Papers

- [*Isospectral Euclidean tetrahedra are congruent*](papers/isospectral-tetrahedra.pdf) (58 pages) gives the main ideas and proves the central steps. It is written for readers who know spectral geometry.
- [*The spectrum of a tetrahedron*](papers/spectrum-of-a-tetrahedron.pdf) (194 pages) contains all proofs and assumes no background in spectral geometry.

The texts explain the proof. The kernel of Lean has checked the formal proof and not the texts, and they say where the two take different routes.

## What to read to trust the statement

The definitions are in one file of about 60 lines, [`HearingTetrahedra/ProblemStatement.lean`](HearingTetrahedra/ProblemStatement.lean), which imports only Mathlib:

- `tetra v` is the convex hull of the four points `v 0, …, v 3`.
- `IsTestFn U u` says that `u` is smooth and has compact support inside `U`.
- `rayleigh u` is the quotient of `∫ |∇u|²` and `∫ u²`.
- `dirichletEigenvalue U k` is the `k`-th eigenvalue, for `k ≥ 1`, given by the Courant–Fischer formula: the infimum, over `k` linearly independent test functions, of the largest Rayleigh quotient on their span.

All other definitions serve the proof, and the theorem can be read without them. A separate theorem, `Dirichlet.dirichletEigenvalue_eq_value`, says that on a bounded open set these numbers are the eigenvalues of the Friedrichs Laplacian in increasing order and with multiplicity.

The definitions and `Claim` are the statement of problem [QED-M009](https://floration.github.io/QED/#QED-M009) by floration, taken from [floration/QED](https://github.com/floration/QED) and published on [Prove2Me](https://prove2.me) as the definition `QED_M009` under the Apache License 2.0; only comments and imports are changed. The namespace `OpenProblems.QEDM009` comes from there.

## Outline of the proof

**Why a tetrahedron is harder than a triangle.** For a triangle, the heat trace $\sum_k e^{-t\lambda_k}$ at small times gives the area, the perimeter and the sum of the reciprocal angles, and three numbers determine a triangle. For a tetrahedron the expansion at small times is

$$(4\pi t)^{3/2}\sum_k e^{-t\lambda_k}=V-\frac{\sqrt\pi}{2}\,S\,t^{1/2}+\frac{E}{6}\,t-c\,t^{3/2}+\varepsilon(t),\qquad E=\sum_{\text{edges}}\ell\Bigl(\frac{\pi^2}{\theta}-\theta\Bigr),$$

with the volume $V$, the surface area $S$, the edge lengths $\ell$ and the dihedral angles $\theta$. The error $\varepsilon(t)$ is smaller than every power of $t$. Four coefficients cannot determine six edge lengths, so the proof takes more from the spectrum: first the error $\varepsilon(t)$, then the wave trace at one time.

**The bridge formula.** Let $a_0,\dots,a_3$ be the outward face normals, each scaled to the reciprocal of its altitude, and let $\beta$ be the Brownian bridge in space whose covariance in each coordinate is $2(\min(s,s')-ss')$. This is twice the covariance of the standard bridge, because the heat equation here is $\partial_t u=\Delta u$ without a factor $\frac12$. Then for every $t>0$

$$(4\pi t)^{3/2}\sum_k e^{-t\lambda_k}=V\cdot\mathbb E\,\bigl(1-\sqrt t\,X\bigr)_+^3,\qquad X=\sum_i\max_s\, a_i\cdot\beta_s .$$

The reason is elementary. The points $x$ for which the curve $x+\sqrt t\,\beta$ stays in the tetrahedron form a smaller copy of the tetrahedron, with the scale factor $1-\sqrt t\,X$. So the spectrum determines the law of $X$.

**The contact number.** The law of $X$ is read through its exponential moments. $\mathbb E\,e^{\sqrt N X}$ grows like $N^{(r+1)/2}e^{R^2N}$. To find $R$ and $r$, put the four vectors $a_i$ in a cyclic order and take the smallest ball that contains the partial sums $0,\ a_i,\ a_i+a_j,\ a_i+a_j+a_k$. The number $R$ is the largest radius over all orders, and $r\in\{2,3,4\}$, the contact number, is the largest number of partial sums on the boundary of such a ball of radius $R$. Behind the leading term there is an expansion in powers of $N^{-1/2}$, and the dihedral angles enter its coefficients through the exponents $\pi/\theta$. If $r\le 3$, these data together with $V$, $S$ and $E$ determine the tetrahedron.

**Nine types and 45 pairs.** If $r=4$, the tetrahedron has exactly one of nine types, according to the orders and partial sums that reach the radius $R$. Two isospectral tetrahedra could have any two types, equal or different, which makes 45 pairs. The heat trace settles 34 of them: it shows that the two tetrahedra are congruent, or that such a pair does not exist. For the other 11 pairs the expansion has too few terms. For one type, which contains an open set of tetrahedra, it is a single term.

**The first active time.** For these pairs the proof uses the wave trace $\sum_k\cos(t\sqrt{\lambda_k})$. An edge with dihedral angle $\pi/n$ can be unfolded by reflections and does not disturb a wave. The other edges are called active. Let $L$ be the least perimeter of a triangle in the tetrahedron that has a corner on an active edge and whose corners together meet all four faces. No closed ray shorter than $L$ touches an active edge, and the closed rays of length $L$ that do so belong to a finite list of least triangles. The proof shows that the trace is negligible where no ray passes, and computes the contribution of each least triangle at the time $L$ from the wave of a wedge near its diffracted front.

**The last step.** Each contribution contains a few numbers: the dihedral angle at the active edge, the sine of the angle between this edge and the opposite one, and a frozen angle that fixes the position of the triangle. The contributions have different singularities or different exponents, and their weights are positive, so they can be separated and none can cancel another. One of them, together with $V$, $S$, $E$ and one more number from the time $L$, determines the tetrahedron.

## From the main steps to the code

The names begin with `HearingTetrahedra`, which is omitted. [`MainTheorem.lean`](HearingTetrahedra/MainTheorem.lean) puts the steps together. In the code a least triangle with its numbers is called a row, and the numbers that identify it are its key.

| Step | Theorem | Module |
|---|---|---|
| Eigenbasis of the Dirichlet Laplacian | `Dirichlet.exists_dirichletEigenbasis` | [Dirichlet/Eigenbasis](HearingTetrahedra/Dirichlet/Eigenbasis.lean) |
| Min-max numbers are the eigenvalues | `Dirichlet.dirichletEigenvalue_eq_value` | [Dirichlet/MinMax/Eigenvalues](HearingTetrahedra/Dirichlet/MinMax/Eigenvalues.lean) |
| Heat trace as a bridge expectation | `HeatTrace.heat_eq_bridge` | [HeatTrace/BridgeReading](HearingTetrahedra/HeatTrace/BridgeReading.lean) |
| Mean product of two bridge maxima | `BridgeLaw.bridgeCrossMoment` | [CrossMoment/BridgeCrossMoment](HearingTetrahedra/CrossMoment/BridgeCrossMoment.lean) |
| Volume, surface area, edge sum, radius and contact number four | `ContactRate.spectralHeatData_of_crossMoment` | [ContactRate/SpectralRadius](HearingTetrahedra/ContactRate/SpectralRadius.lean) |
| Two-face amplitude | `GermFormula.BlockAmplitude.planarKernelLimit` | [GermFormula/PlanarKernelTheorem](HearingTetrahedra/GermFormula/PlanarKernelTheorem.lean) |
| At most three contacts | `lowContactInverse` | [MainTheorem](HearingTetrahedra/MainTheorem.lean) |
| Nine types | `ContactTypes.four_on_iff_unique_geometric_label` | [ContactTypes/UniqueType](HearingTetrahedra/ContactTypes/UniqueType.lean) |
| The 34 pairs | `Rigidity.congruent_of_not_wavePair` | [Rigidity/TypePairs](HearingTetrahedra/Rigidity/TypePairs.lean) |
| Finite propagation speed for local models | `Wave.LocalModel.localComparison` | [Wave/LocalModel/LocalComparison](HearingTetrahedra/Wave/LocalModel/LocalComparison.lean) |
| The wave of a wedge near its front | `Wave.WedgeFrontKernel.wedgeFrontKernel` | [Wave/WedgeFrontKernel/FrontKernelTheorem](HearingTetrahedra/Wave/WedgeFrontKernel/FrontKernelTheorem.lean) |
| The same where two fronts meet | `Wave.WedgeFrontPole.wedgeFrontPole` | [Wave/WedgeFrontPole/FrontPoleTheorem](HearingTetrahedra/Wave/WedgeFrontPole/FrontPoleTheorem.lean) |
| Rays at the first active time | `Wave.PeriodicTrace.minimizersCarried` | [Wave/PeriodicTrace/MinimizersCarried](HearingTetrahedra/Wave/PeriodicTrace/MinimizersCarried.lean) |
| Finitely many families of rays | `Wave.PeriodicTrace.finiteCarriers` | [Wave/PeriodicTrace/WordBoundPolygon](HearingTetrahedra/Wave/PeriodicTrace/WordBoundPolygon.lean) |
| Decay of the trace away from rays | `Wave.ForbiddenTrace.forbiddenTrace` | [Wave/ForbiddenTrace/ForbiddenTraceTheorem](HearingTetrahedra/Wave/ForbiddenTrace/ForbiddenTraceTheorem.lean) |
| Trace at the first active time | `waveTracePresentations` | [MainTheorem](HearingTetrahedra/MainTheorem.lean) |
| Independence of the terms | `Wave.KeySeparation.waveKernelSeparation` | [Wave/KeySeparation](HearingTetrahedra/Wave/KeySeparation.lean) |
| From one term to the tetrahedron | `Inverse.equalMultiplicityInverse` | [Inverse/EqualMultiplicity](HearingTetrahedra/Inverse/EqualMultiplicity.lean) |
| The 11 pairs | `Rigidity.congruent_of_wavePair` | [Rigidity/TypePairs](HearingTetrahedra/Rigidity/TypePairs.lean) |
| Main theorem | `congruent_of_isospectral` | [MainTheorem](HearingTetrahedra/MainTheorem.lean) |

## Using the library

These parts are stated without reference to tetrahedra or to the main theorem, and they can be imported alone. An exception is Schläfli's formula, which is about a moving tetrahedron. The prefix `HearingTetrahedra` is omitted again. "Domain" means a nonempty open subset of three-dimensional Euclidean space.

| Result | Theorem | Module |
|---|---|---|
| The energy space of a bounded open set embeds compactly in L², and the resolvent of the Friedrichs Laplacian is compact | `Dirichlet.CellRellich.inclusion_compact`, `Dirichlet.CellRellich.resolvent_compact` | [Dirichlet/CellRellich](HearingTetrahedra/Dirichlet/CellRellich.lean) |
| A bounded domain has an orthonormal basis of Dirichlet eigenfunctions, with positive nondecreasing eigenvalues that tend to infinity | `Dirichlet.exists_dirichletEigenbasis` | [Dirichlet/Eigenbasis](HearingTetrahedra/Dirichlet/Eigenbasis.lean) |
| Courant–Fischer: on a bounded domain the min-max numbers over real test functions are these eigenvalues | `Dirichlet.dirichletEigenvalue_eq_value` | [Dirichlet/MinMax/Eigenvalues](HearingTetrahedra/Dirichlet/MinMax/Eigenvalues.lean) |
| The heat trace of a bounded domain converges for every positive time | `Dirichlet.heatTrace_hasSum` | [Dirichlet/HeatTrace](HearingTetrahedra/Dirichlet/HeatTrace.lean) |
| The heat trace of a bounded convex domain is the limit of cyclic Gaussian integrals over the domain | `HeatTrace.tendsto_cyclicGaussianIntegral_heatTrace` | [HeatTrace/GaussianTrace](HearingTetrahedra/HeatTrace/GaussianTrace.lean) |
| The mean product of the maxima of a planar Brownian bridge in two directions, in closed form for every angle. The covariance is $2(\min(s,s')-ss')$ in each coordinate | `BridgeLaw.bridgeCrossMoment` | [CrossMoment/BridgeCrossMoment](HearingTetrahedra/CrossMoment/BridgeCrossMoment.lean) |
| The joint law at finitely many times of the Brownian bridge of duration $T$ with covariance $2(\min(s,s')-ss'/T)$ | `BrownianBridgeSamples.hasLaw_samples` | [Library/BrownianBridgeSamples](HearingTetrahedra/Library/BrownianBridgeSamples.lean) |
| Parseval's identity for the Bessel modes of a wedge of any opening less than `π` | `Wave.LocalModel.parsevalOn_wedge` | [Wave/LocalModel/WedgeParseval](HearingTetrahedra/Wave/LocalModel/WedgeParseval.lean) |
| The half-wave kernel of such a wedge near the diffracted front, up to every power of the frequency, and the case where this front meets the direct or the reflected one | `Wave.WedgeFrontKernel.wedgeFrontKernel`, `Wave.WedgeFrontPole.wedgeFrontPole` | [Wave/WedgeFrontKernel/FrontKernelTheorem](HearingTetrahedra/Wave/WedgeFrontKernel/FrontKernelTheorem.lean), [Wave/WedgeFrontPole/FrontPoleTheorem](HearingTetrahedra/Wave/WedgeFrontPole/FrontPoleTheorem.lean) |
| Stationary phase in any finite dimension for a nondegenerate diagonal quadratic phase, with all derivatives in the frequency and uniform constants for compact families of amplitudes | `StationaryPhase.Diagonal.uniform_stationarySymbol` | [Library/StationaryPhase/FiniteDimensionalStationary](HearingTetrahedra/Library/StationaryPhase/FiniteDimensionalStationary.lean) |
| The Morse lemma with parameters | `StationaryPhase.exists_diagonal_morse_chart` | [Library/StationaryPhase/DiagonalMorse](HearingTetrahedra/Library/StationaryPhase/DiagonalMorse.lean) |
| Ax's differential form of Schanuel's conjecture (1971), with versions for power series and for analytic functions | `AxSchanuel.ax_schanuel`, `AxSchanuel.ax_schanuel_powerSeries`, `AxSchanuel.ax_schanuel_analytic` | [Library/AxSchanuel](HearingTetrahedra/Library/AxSchanuel.lean) |
| Schläfli's formula for a moving tetrahedron | `TetraGram.schlaefli` | [Library/SchlaefliFormula](HearingTetrahedra/Library/SchlaefliFormula.lean) |

To use the library in another project, add this to its `lakefile.lean`:

```lean
require hearingTetrahedra from git
  "https://github.com/xiangyazi24/hearing-tetrahedra-public" @ "main"
```

## Build

The library uses Lean 4.33.1 and Mathlib at the commit `0df444a`. Both are pinned, together with the other dependencies, in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```sh
git clone https://github.com/xiangyazi24/hearing-tetrahedra-public
cd hearing-tetrahedra-public
lake exe cache get
lake build
lake env lean Check.lean
```

The second command of `lake` compiles the 1,468 modules. This took six minutes with 96 threads on a computer with two AMD EPYC 7763 processors; on fewer cores it takes correspondingly longer. The last command prints the statement, the definitions that it uses, and the axioms:

```text
HearingTetrahedra.congruent_of_isospectral : OpenProblems.QEDM009.Claim
...
'HearingTetrahedra.congruent_of_isospectral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Citation

GitHub shows a citation under "Cite this repository", from [CITATION.cff](CITATION.cff). In BibTeX:

```bibtex
@software{huang2026isospectral,
  author  = {Huang, Xiang},
  title   = {Isospectral Tetrahedra Are Congruent, in {Lean}~4},
  year    = {2026},
  version = {1.0.0},
  url     = {https://github.com/xiangyazi24/hearing-tetrahedra-public}
}
```

## Third-party code

Five files are adapted from three other projects and have been modified. All three projects use the Apache License 2.0. [NOTICE](NOTICE) gives the copyright lines, the original files, the commits and the changes.

| File | Adapted from |
|---|---|
| [StrictTie/DividedDifference](HearingTetrahedra/StrictTie/DividedDifference.lean) | [ATLAS](https://github.com/facebookresearch/atlas-lean), copyright Meta Platforms, Inc. and affiliates |
| [EdgeHeat/Rectangle](HearingTetrahedra/EdgeHeat/Rectangle.lean), [EdgeHeat/Cubic](HearingTetrahedra/EdgeHeat/Cubic.lean) | [Arda](https://github.com/DrMurphyIsIn/Arda), by Peter W. Murphy |
| [Library/StationaryPhase/Hadamard](HearingTetrahedra/Library/StationaryPhase/Hadamard.lean), [Library/StationaryPhase/MorseLemma](HearingTetrahedra/Library/StationaryPhase/MorseLemma.lean) | [openai/math](https://github.com/openai/math) |

## Author and license

Xiang Huang, University of Illinois Springfield. Apache License 2.0, see [LICENSE](LICENSE). The files listed under "Third-party code" carry the notices of their sources.
