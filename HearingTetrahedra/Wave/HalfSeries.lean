import HearingTetrahedra.ActiveRow.PhysicalRow
import HearingTetrahedra.ActiveRow.Comparison
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Windowed wave traces, half-series, and Borel germs

A `HalfSeries` is read from a complete expansion in powers of `k^{1/2}` modulo `O(k^{-∞})`;
integer and half-integer powers are kept in one sequence so that the required half-integer
coefficients are unique. Separation of keys uses germs on the positive real punctured
neighborhood of zero.
-/

noncomputable section

open Filter MeasureTheory Bornology Metric
open OpenProblems.QEDM009
open HearingTetrahedra
open TetraGram
open CumulativeOrders
open ActiveRow
open GermReading
open Comparison
open scoped BigOperators Topology
open Classical

namespace HearingTetrahedra.Rigidity

/-- The eigenvalue sequence, starting with the first Dirichlet eigenvalue. -/
def eigenvalueSequence (v : Fin 4 → E3) : ℕ → ℝ := fun n =>
  dirichletEigenvalue (interior (tetra v)) (n + 1)

/-- A smooth compactly supported cutoff equal to one on a neighborhood of `L`. -/
structure WindowCutoff (ρ : ℝ → ℝ) (L ε : ℝ) : Prop where
  /-- Smoothness of every finite order. -/
  smooth : ∀ n : ℕ, ContDiff ℝ n ρ
  /-- Compact support. -/
  compact : HasCompactSupport ρ
  /-- The support lies in the specified window. -/
  support : tsupport ρ ⊆ Set.Ioo (L - ε) (L + ε)
  /-- The cutoff is one near `L`. -/
  near_one : ρ =ᶠ[𝓝 L] 1

/-- Enlarging a cutoff window preserves validity. -/
theorem WindowCutoff.mono {ρ : ℝ → ℝ} {L ε δ : ℝ}
    (h : WindowCutoff ρ L ε) (hεδ : ε ≤ δ) : WindowCutoff ρ L δ :=
  ⟨h.smooth, h.compact, h.support.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith)), h.near_one⟩

/-- An explicit smooth bump supported in the window around `L`. -/
def windowBump (L : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump L where
  rIn := ε / 4
  rOut := ε / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The explicit bump is a valid window cutoff. -/
theorem windowBump_valid (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    WindowCutoff (windowBump L hε) L ε := by
  refine ⟨fun n => (windowBump L hε).contDiff (n := (n : ℕ∞)),
    (windowBump L hε).hasCompactSupport, ?_, (windowBump L hε).eventuallyEq_one⟩
  rw [(windowBump L hε).tsupport_eq, Real.closedBall_eq_Icc]
  change Set.Icc (L - ε / 2) (L + ε / 2) ⊆ _
  exact Set.Icc_subset_Ioo (by linarith) (by linarith)

/-- One eigenvalue contribution to the windowed Fourier trace. -/
def windowedTerm (e : ℕ → ℝ) (ρ : ℝ → ℝ) (k : ℝ) (n : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    Complex.exp (Complex.I * (((k - Real.sqrt (e n)) * t : ℝ) : ℂ)) * (ρ t : ℂ)

/-- The windowed Fourier trace of the eigenvalue sequence. -/
def windowed (e : ℕ → ℝ) (ρ : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∑' n, windowedTerm e ρ k n

/-- An explicit smooth even bump supported in `[-1/2,1/2]` and equal to one on
`[-1/4,1/4]`. -/
def glideBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The weight `ϖ` of the glide profile. -/
def glideWeight : ℝ → ℝ := glideBump

/-- The glide weight is smooth. -/
theorem glideWeight_smooth (n : ℕ) : ContDiff ℝ n glideWeight :=
  glideBump.contDiff (n := (n : ℕ∞))

/-- The glide weight has compact support. -/
theorem glideWeight_compact : HasCompactSupport glideWeight := glideBump.hasCompactSupport

/-- The glide weight is one on a neighborhood of zero. -/
theorem glideWeight_near_one : glideWeight =ᶠ[𝓝 0] 1 := glideBump.eventuallyEq_one

/-- The glide weight is supported in `(-1,1)`. -/
theorem glideWeight_support : tsupport glideWeight ⊆ Set.Ioo (-1) 1 := by
  rw [glideWeight, glideBump.tsupport_eq, Real.closedBall_eq_Icc]
  change Set.Icc (0 - 1 / 2) (0 + 1 / 2) ⊆ _
  exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)

/-- The universal glide profile, with a smooth compactly supported even bump. -/
def glideProfile (L k : ℝ) : ℂ :=
  -(Complex.I / (2 * Real.pi)) * deriv (fun k : ℝ => (k : ℂ) *
    ∫ τ : ℝ, Complex.exp (Complex.I * (((k * L * Real.sqrt (1 - τ ^ 2)) : ℝ) : ℂ)) *
      (glideWeight τ : ℂ)) k

/-- The glide profile after demodulation by `exp(-ikL)`. -/
def demodulatedGlide (L k : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * glideProfile L k

/-- The corrected symbol: the windowed trace minus a multiple of the whole glide profile, both
demodulated by the same factor `exp(-ikL)`. -/
def correctedSymbol (e : ℕ → ℝ) (L : ℝ) (a : ℂ) (ρ : ℝ → ℝ) (k : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((k * L : ℝ) : ℂ))) * (windowed e ρ k - a * glideProfile L k)

/-- Residual of a Laurent expansion starting at the finite top power `k^{N/2}`. -/
def halfResidualFrom (N : ℕ) (f : ℝ → ℂ) (d : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun k => ((k ^ (-(N : ℝ) / 2 : ℝ) : ℝ) : ℂ) * f k
  | j + 1 => fun k => Real.sqrt k * (halfResidualFrom N f d j k - d j)

/-- The first `m+1` coefficients from the finite top power are readable. -/
def HalfThroughFrom (N : ℕ) (f : ℝ → ℂ) (d : ℕ → ℂ) (m : ℕ) : Prop :=
  ∀ j, j ≤ m → Tendsto (halfResidualFrom N f d j) atTop (𝓝 (d j))

/-- Every finite initial segment of the expansion from `k^{N/2}` is readable. -/
def FullExpansionFrom (N : ℕ) (f : ℝ → ℂ) (d : ℕ → ℂ) : Prop :=
  ∀ m, HalfThroughFrom N f d m

/-- Coefficients after raising the permitted top power by `n` half-powers. -/
def shiftCoeffs (n : ℕ) (d : ℕ → ℂ) : ℕ → ℂ := fun j =>
  if j < n then 0 else d (j - n)

/-- Complete Laurent expansions from the same top power have unique coefficients. -/
theorem half_reading_unique {N : ℕ} {f : ℝ → ℂ} {d e : ℕ → ℂ} {m j : ℕ}
    (hd : HalfThroughFrom N f d m) (he : HalfThroughFrom N f e m) (hj : j ≤ m) : d j = e j := by
  have hr : ∀ i, i ≤ m + 1 → halfResidualFrom N f d i = halfResidualFrom N f e i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hle : i ≤ m := Nat.le_of_succ_le_succ hi
      have heq := ih (Nat.le_trans hle (Nat.le_succ m))
      have hlim := hd i hle
      rw [heq] at hlim
      have hcoef : d i = e i := tendsto_nhds_unique hlim (he i hle)
      funext k
      simp only [halfResidualFrom, heq, hcoef]
  have hlim := hd j hj
  rw [hr j (Nat.le_trans hj (Nat.le_succ m))] at hlim
  exact tendsto_nhds_unique hlim (he j hj)

/-- Subtraction preserves expansions from the same top power. -/
theorem fullExpansionFrom_sub {N : ℕ} {f g : ℝ → ℂ} {d e : ℕ → ℂ}
    (hf : FullExpansionFrom N f d) (hg : FullExpansionFrom N g e) :
    FullExpansionFrom N (fun k => f k - g k) (fun j => d j - e j) := by
  intro m j hj
  have hrec : halfResidualFrom N (fun k => f k - g k) (fun j => d j - e j) j =
      fun k => halfResidualFrom N f d j k - halfResidualFrom N g e j k := by
    induction j with
    | zero => funext k; simp only [halfResidualFrom]; ring
    | succ j ih =>
      funext k
      simp only [halfResidualFrom, ih (Nat.le_trans (Nat.le_succ j) hj)]
      ring
  rw [hrec]
  exact (hf m j hj).sub (hg m j hj)

/-- Scalar multiplication preserves expansions from the same top power. -/
theorem fullExpansionFrom_const_smul {N : ℕ} {f : ℝ → ℂ} {d : ℕ → ℂ} (a : ℂ)
    (hf : FullExpansionFrom N f d) : FullExpansionFrom N (fun k => a * f k) (fun j => a * d j) := by
  intro m j hj
  have hrec : halfResidualFrom N (fun k => a * f k) (fun j => a * d j) j =
      fun k => a * halfResidualFrom N f d j k := by
    induction j with
    | zero => funext k; simp only [halfResidualFrom]; ring
    | succ j ih =>
      funext k
      simp only [halfResidualFrom, ih (Nat.le_trans (Nat.le_succ j) hj)]
      ring
  rw [hrec]
  exact (hf m j hj).const_mul a

/-- The inserted coefficients are followed by the original sequence. -/
theorem shiftCoeffs_add (n : ℕ) (d : ℕ → ℂ) (j : ℕ) : shiftCoeffs n d (n + j) = d j := by
  simp [shiftCoeffs]

/-- Inserting one more zero coefficient. -/
theorem shiftCoeffs_succ (n : ℕ) (d : ℕ → ℂ) :
    shiftCoeffs (n + 1) d = shiftCoeffs 1 (shiftCoeffs n d) := by
  funext j
  simp only [shiftCoeffs]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)

/-- After one inserted zero the residuals agree for all large `k`. -/
theorem halfResidualFrom_shift (N : ℕ) (f : ℝ → ℂ) (d : ℕ → ℂ) (j : ℕ) :
    halfResidualFrom (N + 1) f (shiftCoeffs 1 d) (j + 1) =ᶠ[atTop] halfResidualFrom N f d j := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : Real.sqrt k * k ^ (-((N + 1 : ℕ) : ℝ) / 2) = k ^ (-(N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk]
      congr 1
      push_cast
      ring
    have hs : shiftCoeffs 1 d 0 = 0 := by simp [shiftCoeffs]
    change (Real.sqrt k : ℂ) * (((k ^ (-((N + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * f k -
      shiftCoeffs 1 d 0) = ((k ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * f k
    rw [hs, sub_zero, ← mul_assoc, ← Complex.ofReal_mul, hp]
  | succ j ih =>
    filter_upwards [ih] with k hk
    have hs : shiftCoeffs 1 d (j + 1) = d j := by
      rw [Nat.add_comm]
      exact shiftCoeffs_add 1 d j
    change (Real.sqrt k : ℂ) * (halfResidualFrom (N + 1) f (shiftCoeffs 1 d) (j + 1) k -
      shiftCoeffs 1 d (j + 1)) = (Real.sqrt k : ℂ) * (halfResidualFrom N f d j k - d j)
    rw [hk, hs]

/-- Raising the permitted top power by one half-power inserts a zero coefficient. -/
theorem fullExpansionFrom_shift {N : ℕ} {f : ℝ → ℂ} {d : ℕ → ℂ}
    (h : FullExpansionFrom N f d) : FullExpansionFrom (N + 1) f (shiftCoeffs 1 d) := by
  intro m j _
  cases j with
  | zero =>
    have hr := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have hz := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr
    rw [Complex.ofReal_zero] at hz
    have hm := hz.mul (h 0 0 le_rfl)
    rw [zero_mul] at hm
    have hs : shiftCoeffs 1 d 0 = 0 := by simp [shiftCoeffs]
    rw [hs]
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : k ^ (-(1 / 2 : ℝ)) * k ^ (-(N : ℝ) / 2) = k ^ (-((N + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add hk]
      congr 1
      push_cast
      ring
    change ((k ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((k ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * f k) =
      ((k ^ (-((N + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * f k
    rw [← mul_assoc, ← Complex.ofReal_mul, hp]
  | succ j =>
    have hs : shiftCoeffs 1 d (j + 1) = d j := by
      rw [Nat.add_comm]
      exact shiftCoeffs_add 1 d j
    rw [hs]
    exact (h j j le_rfl).congr' (halfResidualFrom_shift N f d j).symm

/-- Any permitted top power can be raised by any number of half-powers. -/
theorem fullExpansionFrom_add {N : ℕ} {f : ℝ → ℂ} {d : ℕ → ℂ}
    (h : FullExpansionFrom N f d) (n : ℕ) :
    FullExpansionFrom (N + n) f (shiftCoeffs n d) := by
  induction n with
  | zero =>
    have he : shiftCoeffs 0 d = d := by
      funext j
      simp [shiftCoeffs]
    rw [he]
    exact h
  | succ n ih =>
    rw [shiftCoeffs_succ]
    exact fullExpansionFrom_shift ih

/-- The negative half-integer series of the corrected symbol. For every cutoff in some window
around `L`, the symbol corrected by the glide multiplier `a` has a complete expansion in powers
of `k^{1/2}`, from some finite top power `k^{N/2}` downward.  The coefficient of `k^{1/2}` is
zero, which fixes `a`, and the coefficient of `k^{-1/2-j}` is `c j`.  Integer powers and the
powers `k^{3/2}, k^{5/2}, …` are unrestricted. -/
def HalfSeries (e : ℕ → ℝ) (L : ℝ) (a : ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε →
    ∃ (N : ℕ) (d : ℕ → ℂ), (0 < N → d (N - 1) = 0) ∧
      (∀ j, c j = d (N + 1 + 2 * j)) ∧ FullExpansionFrom N (correctedSymbol e L a ρ) d

/-- The demodulated glide profile has a complete expansion from `k^{1/2}` downward, and its
coefficient of `k^{1/2}` is nonzero. -/
def GlideProfileSeparation : Prop :=
  ∀ (L : ℝ), 0 < L → ∃ d : ℕ → ℂ, d 0 ≠ 0 ∧ FullExpansionFrom 1 (demodulatedGlide L) d

/-- Half-series are unique, including their shape-dependent glide multipliers. -/
theorem halfSeries_unique {e : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (glide : GlideProfileSeparation) {a a' : ℂ} {c c' : ℕ → ℂ}
    (h : HalfSeries e L a c) (h' : HalfSeries e L a' c') : a = a' ∧ c = c' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  have hρ := windowBump_valid L (lt_min hε hε')
  obtain ⟨N, d, hd0, hcd, hd⟩ := h _ (hρ.mono (min_le_left _ _))
  obtain ⟨N', d', hd0', hcd', hd'⟩ := h' _ (hρ.mono (min_le_right _ _))
  obtain ⟨g, hg0, hg⟩ := glide L hL
  obtain ⟨M, m, m', r, hm, hm', hr⟩ : ∃ M m m' r : ℕ, M = N + m ∧ M = N' + m' ∧ M = 1 + r :=
    ⟨N + N' + 1, N' + 1, N + 1, N + N', by omega, by omega, by omega⟩
  have hdM := fullExpansionFrom_add hd m
  rw [← hm] at hdM
  have hdM' := fullExpansionFrom_add hd' m'
  rw [← hm'] at hdM'
  have hgM := fullExpansionFrom_add hg r
  rw [← hr] at hgM
  have hsub := fullExpansionFrom_sub hdM hdM'
  have hfun : (fun k => correctedSymbol e L a (windowBump L (lt_min hε hε')) k -
      correctedSymbol e L a' (windowBump L (lt_min hε hε')) k) =
      fun k => (a' - a) * demodulatedGlide L k := by
    funext k
    unfold correctedSymbol demodulatedGlide
    ring
  rw [hfun] at hsub
  have hz (n s : ℕ) (dn : ℕ → ℂ) (hn : M = n + s) (h0 : 0 < n → dn (n - 1) = 0) :
      shiftCoeffs s dn (M - 1) = 0 := by
    simp only [shiftCoeffs]
    split_ifs with hlt
    · rfl
    · rw [show M - 1 - s = n - 1 by omega]
      exact h0 (by omega)
  have hlead : (a' - a) * shiftCoeffs r g (M - 1) =
      shiftCoeffs m d (M - 1) - shiftCoeffs m' d' (M - 1) :=
    half_reading_unique (fullExpansionFrom_const_smul (a' - a) hgM (M - 1)) (hsub (M - 1)) le_rfl
  rw [hz N m d hm hd0, hz N' m' d' hm' hd0', sub_self, show M - 1 = r + 0 by omega,
    shiftCoeffs_add] at hlead
  have haa : a' = a := sub_eq_zero.mp ((mul_eq_zero.mp hlead).resolve_right hg0)
  subst haa
  refine ⟨rfl, funext fun j => ?_⟩
  have hu : shiftCoeffs m d (M + 1 + 2 * j) = shiftCoeffs m' d' (M + 1 + 2 * j) :=
    half_reading_unique (hdM _) (hdM' _) le_rfl
  rw [show M + 1 + 2 * j = m + (N + 1 + 2 * j) by omega, shiftCoeffs_add,
    show m + (N + 1 + 2 * j) = m' + (N' + 1 + 2 * j) by omega, shiftCoeffs_add] at hu
  rw [hcd j, hcd' j, hu]

/-- Germs on the positive real punctured neighborhood of zero. -/
abbrev WaveGerm := Filter.Germ (𝓝[>] (0 : ℝ)) ℝ

/-- The universal even wedge function before division by `Qσ`. -/
def waveVaryingFn (k : Key) : ℝ → ℝ := fun z =>
  (k.wedge (k.c₀ + k.c₁ * Real.sqrt z) + k.wedge (k.c₀ - k.c₁ * Real.sqrt z)) / 2

/-- The universal even wedge germ. -/
def waveVarying (k : Key) : WaveGerm := Filter.Germ.ofFun (l := 𝓝[>] (0 : ℝ)) (waveVaryingFn k)

/-- The constant function. -/
def waveOneFn : ℝ → ℝ := fun _ => 1

/-- The constant germ. -/
def waveOne : WaveGerm := Filter.Germ.ofFun (l := 𝓝[>] (0 : ℝ)) waveOneFn

/-- The positive-key analytic reads of the explicit universal kernel on germs. -/
def WaveKernelSeparation : Prop :=
  HasRead (Comparison.vary (fun k => (waveVarying k : WaveGerm))) waveOne

/-- The nonzero constant germ. -/
theorem waveOne_ne : waveOne ≠ 0 := by
  intro h
  have he : waveOneFn =ᶠ[𝓝[>] 0] fun _ => 0 := Filter.Germ.coe_eq.mp h
  exact one_ne_zero (Filter.const_eventuallyEq.mp he)

/-- The change of variable in the Borel transform. -/
def borelZ (L : ℝ) (ζ : ℂ) : ℂ := (1 + Complex.I * ζ / L) ^ (-2 : ℤ) - 1

/-- The explicit normalization of the Borel transform. -/
def borelU (L : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / 4) * (L / 2 : ℂ) ^ (1 / 2 : ℂ) / (2 * Real.pi) *
    ((1 + Complex.I * ζ / L) / (1 + Complex.I * ζ / (2 * L)) ^ (1 / 2 : ℂ))

/-- The normalized analytic germ `U_L(ζ) g(z(ζ))`. -/
def borelNormalized (L : ℝ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ := borelU L ζ * g (borelZ L ζ)

/-- The inverse change of variable on the principal local branch. -/
def borelZInv (L : ℝ) (x : ℂ) : ℂ :=
  -(Complex.I * L) * (((1 + x) ^ (1 / 2 : ℂ))⁻¹ - 1)

/-- The formal series with Taylor coefficients `c j / Γ(j+1/2)`. -/
def borelSeries (c : ℕ → ℂ) (ζ : ℂ) : ℂ :=
  ∑' j, (c j / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)) * ζ ^ j

/-- Canonical reconstruction of a real row germ from its Borel coefficients. -/
def borelRowGerm (L : ℝ) (c : ℕ → ℂ) : WaveGerm :=
  Filter.Germ.ofFun (l := 𝓝[>] (0 : ℝ)) (fun x : ℝ => ((borelU L (borelZInv L (x : ℂ)))⁻¹ *
    borelSeries c (borelZInv L (x : ℂ))).re)

/-- The real finite row sum before taking its germ. -/
def rowSum {n : ℕ} (rows : Fin n → Row) : ℝ → ℝ := fun z =>
  ∑ i, (rows i).term waveVaryingFn waveOneFn z

/-- The positive-real germ of a finite row sum. -/
def rowGerm {n : ℕ} (rows : Fin n → Row) : WaveGerm :=
  ∑ i, (rows i).term (fun k => (waveVarying k : WaveGerm)) waveOne

/-- The row germ is the germ of the finite real row sum. -/
theorem rowGerm_eq_ofFun {n : ℕ} (rows : Fin n → Row) :
    rowGerm rows = Filter.Germ.ofFun (l := 𝓝[>] (0 : ℝ)) (rowSum rows) := by
  have hs : rowSum rows = ∑ i, (rows i).term waveVaryingFn waveOneFn := by
    funext z
    simp only [rowSum, Finset.sum_apply]
  rw [hs]
  exact (map_sum (Filter.Germ.coeAddHom (𝓝[>] (0 : ℝ)))
    (fun i => (rows i).term waveVaryingFn waveOneFn) Finset.univ).symm

/-- The finite row sum extends to an analytic function `g` at zero over the complex numbers, and
`U_L(ζ) g(z(ζ))` has the Taylor coefficients `c j / Γ(j+1/2)`. -/
def BorelRowExpansion (L : ℝ) {n : ℕ} (rows : Fin n → Row) (c : ℕ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    (∀ᶠ x : ℝ in 𝓝[>] 0, g (x : ℂ) = (rowSum rows x : ℂ)) ∧
    ∀ j, iteratedDeriv j (borelNormalized L g) 0 =
      c j * (Nat.factorial j : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)

/-- The Borel change of variable fixes zero. -/
theorem borelZ_zero (L : ℝ) : borelZ L 0 = 0 := by simp [borelZ]

/-- The Borel change of variable is analytic at zero. -/
theorem analyticAt_borelZ (L : ℝ) : AnalyticAt ℂ (borelZ L) 0 := by
  have h : AnalyticAt ℂ (fun ζ : ℂ => 1 + Complex.I * ζ / L) 0 := by fun_prop
  exact (h.zpow (by simp)).sub analyticAt_const

/-- The Borel normalization is analytic at zero. -/
theorem analyticAt_borelU (L : ℝ) : AnalyticAt ℂ (borelU L) 0 := by
  have h₁ : AnalyticAt ℂ (fun ζ : ℂ => 1 + Complex.I * ζ / L) 0 := by fun_prop
  have h₂ : AnalyticAt ℂ (fun ζ : ℂ => 1 + Complex.I * ζ / (2 * L)) 0 := by fun_prop
  have h₃ : AnalyticAt ℂ (fun ζ : ℂ => (1 + Complex.I * ζ / (2 * L)) ^ (1 / 2 : ℂ)) 0 :=
    h₂.cpow analyticAt_const (by simp)
  exact analyticAt_const.mul (h₁.div h₃ (by simp))

/-- The Borel normalization does not vanish at zero. -/
theorem borelU_zero_ne {L : ℝ} (hL : 0 < L) : borelU L 0 ≠ 0 := by
  have h : (L / 2 : ℂ) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') two_ne_zero
  have hp : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc : (L / 2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h]
    exact Complex.exp_ne_zero _
  have hr : (1 + Complex.I * 0 / L) / (1 + Complex.I * 0 / (2 * L)) ^ (1 / 2 : ℂ) = (1 : ℂ) := by
    simp
  unfold borelU
  rw [hr, mul_one]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hc) hp

/-- The local inverse of the Borel change of variable tends to zero at zero. -/
theorem tendsto_borelZInv (L : ℝ) :
    Tendsto (fun x : ℝ => borelZInv L (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : AnalyticAt ℂ (fun x : ℂ => 1 + x) 0 := by fun_prop
  have h₂ : AnalyticAt ℂ (fun x : ℂ => (1 + x) ^ (1 / 2 : ℂ)) 0 :=
    h₁.cpow analyticAt_const (by simp)
  have h₃ : AnalyticAt ℂ (borelZInv L) 0 :=
    analyticAt_const.mul ((h₂.inv (by simp)).sub analyticAt_const)
  have h₄ : borelZInv L ((0 : ℝ) : ℂ) = 0 := by simp [borelZInv]
  have h₅ : ContinuousAt (borelZInv L) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact h₃.continuousAt
  have h₆ := h₅.tendsto.comp (Complex.continuous_ofReal.tendsto (0 : ℝ))
  rw [h₄] at h₆
  exact h₆.mono_left nhdsWithin_le_nhds

/-- On positive reals the local branch inverts the Borel change of variable. -/
theorem borelZ_borelZInv {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : 0 < x) :
    borelZ L (borelZInv L (x : ℂ)) = x := by
  have h1 : (1 + x : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 + x : ℝ) ≠ 0 by positivity)
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  let w : ℂ := (1 + x : ℂ) ^ (1 / 2 : ℂ)
  have hw2 : w ^ 2 = 1 + x := by
    dsimp only [w]
    rw [← Complex.cpow_nat_mul]
    norm_num
  have hlin : 1 + Complex.I * borelZInv L (x : ℂ) / L = w⁻¹ := by
    change 1 + Complex.I * (-(Complex.I * L) * (w⁻¹ - 1)) / L = w⁻¹
    rw [show Complex.I * (-(Complex.I * L) * (w⁻¹ - 1)) =
      -(Complex.I * Complex.I) * (w⁻¹ - 1) * L by ring, Complex.I_mul_I,
      mul_div_cancel_right₀ _ hLc]
    ring
  unfold borelZ
  rw [hlin, inv_zpow, zpow_neg, inv_inv, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hw2]
  ring

/-- An analytic function is the sum of the Borel series of its Taylor coefficients. -/
theorem eventually_eq_borelSeries {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {c : ℕ → ℂ}
    (hc : ∀ j, iteratedDeriv j F 0 =
      c j * (Nat.factorial j : ℂ) / (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ)) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), F ζ = borelSeries c ζ := by
  filter_upwards [hasFPowerSeriesAt_iff.mp hF.hasFPowerSeriesAt] with ζ hζ
  rw [zero_add] at hζ
  rw [← hζ.tsum_eq]
  unfold borelSeries
  refine tsum_congr fun j => ?_
  have hj : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [FormalMultilinearSeries.coeff_ofScalars, hc j, smul_eq_mul, mul_comm (ζ ^ j)]
  congr 1
  rw [div_right_comm, mul_div_cancel_right₀ _ hj]

/-- The row germ is recovered from the half-series coefficients: this is the
Taylor series of an analytic function, read through the inverse change of
variable. -/
theorem rowGerm_eq_borelRowGerm {L : ℝ} (hL : 0 < L) {n : ℕ} {rows : Fin n → Row} {c : ℕ → ℂ}
    (h : BorelRowExpansion L rows c) : rowGerm rows = borelRowGerm L c := by
  obtain ⟨g, hg, hrow, htaylor⟩ := h
  have hgz : AnalyticAt ℂ (fun ζ => g (borelZ L ζ)) 0 :=
    AnalyticAt.fun_comp (by rw [borelZ_zero]; exact hg) (analyticAt_borelZ L)
  have hF : AnalyticAt ℂ (borelNormalized L g) 0 := (analyticAt_borelU L).mul hgz
  have hs := (tendsto_borelZInv L).eventually (eventually_eq_borelSeries hF htaylor)
  have hU := (tendsto_borelZInv L).eventually
    ((analyticAt_borelU L).continuousAt.eventually_ne (borelU_zero_ne hL))
  rw [rowGerm_eq_ofFun]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [hrow, hs, hU, self_mem_nhdsWithin] with x hx hs hU hpos
  rw [← hs, borelNormalized, borelZ_borelZInv hL hpos, ← mul_assoc, inv_mul_cancel₀ hU, one_mul,
    hx, Complex.ofReal_re]

/-- The coefficient sequence of a half-series, when it exists.  Uniqueness of
`HalfSeries` makes the choice immaterial. -/
def spectralCoefficient (e : ℕ → ℝ) (L : ℝ) : ℕ → ℂ :=
  if h : ∃ (a : ℂ) (c : ℕ → ℂ), HalfSeries e L a c then
    Classical.choose (Classical.choose_spec h)
  else 0

/-- The spectrally defined asymptotic signal on positive-real germs. -/
def halfSignal (e : ℕ → ℝ) (L : ℝ) : WaveGerm :=
  if 0 < L then borelRowGerm L (spectralCoefficient e L) else 0

/-- A half-series computes the signal. -/
theorem halfSignal_of_halfSeries {e : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (glide : GlideProfileSeparation) {a : ℂ} {c : ℕ → ℂ} (h : HalfSeries e L a c) :
    halfSignal e L = borelRowGerm L c := by
  unfold halfSignal spectralCoefficient
  rw [if_pos hL]
  have hex : ∃ (a : ℂ) (c : ℕ → ℂ), HalfSeries e L a c := ⟨a, c, h⟩
  rw [dif_pos hex]
  let a₀ : ℂ := Classical.choose hex
  let c₀ : ℕ → ℂ := Classical.choose (Classical.choose_spec hex)
  have h₀ : HalfSeries e L a₀ c₀ := Classical.choose_spec (Classical.choose_spec hex)
  exact congrArg (borelRowGerm L) (halfSeries_unique hL glide h₀ h).2

/-- At the first active time the spectral signal is the row-sum germ. -/
theorem halfSignal_of_row {e : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (glide : GlideProfileSeparation) {a : ℂ} {c : ℕ → ℂ} {n : ℕ} {rows : Fin n → Row}
    (h : HalfSeries e L a c) (hg : BorelRowExpansion L rows c) :
    halfSignal e L = rowGerm rows := by
  rw [halfSignal_of_halfSeries hL glide h, rowGerm_eq_borelRowGerm hL hg]

/-- The zero half-series gives the zero signal, whatever the glide multiplier. -/
theorem halfSignal_eq_zero_of_halfSeries {e : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (glide : GlideProfileSeparation) {a : ℂ} (h : HalfSeries e L a 0) :
    halfSignal e L = 0 := by
  rw [halfSignal_of_halfSeries hL glide h]
  simp only [borelRowGerm, borelSeries, Pi.zero_apply, zero_div, zero_mul, tsum_zero, mul_zero]
  exact Filter.Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ => rfl)

end HearingTetrahedra.Rigidity
