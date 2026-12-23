import HearingTetrahedra.Wave.ForbiddenArc.PositiveSheet
import HearingTetrahedra.Wave.ForbiddenArc.DiagMultiplier

/-! # Absolute diagonal trace bounds for a tested wave sheet

First establish the diagonal trace-ideal pairing on a Hilbert basis. Then
sharpen the cell-averaging resolvent estimate to the square of the mesh
size and sum the Fourier window over Dirichlet frequencies. The
cube here counts *frequencies*, not Laplace eigenvalues. Both signed
half-wave sheets have the same estimate; in unitary energy coordinates
the bound for the direct sum is the sum of these two bounds.
-/
noncomputable section

open HearingTetrahedra.TetraGram TopologicalSpace
open scoped InnerProductSpace BigOperators Topology SchwartzMap

namespace HearingTetrahedra.Wave.ForbiddenArc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Trace norm on a diagonal multiplier, only used with summability of
the absolute diagonal. No general Schatten-ideal definition is assumed. -/
def absoluteDiagonal (a : ℕ → ℂ) : ℝ := ∑' i, ‖a i‖

/-- Absolutely convergent nuclear decomposition in operator norm, not just
pointwise convergence of an orthogonal expansion. -/
theorem diagonal_nuclear_expansion [CompleteSpace H] (b : HilbertBasis ℕ ℂ H)
    (F : BoundedSymbol ℕ) (hs : Summable (fun n : ℕ => ‖F n‖)) :
    HasSum (fun n => F n • InnerProductSpace.rankOne ℂ (b n) (b n)) (diagMultiplier b F) := by
  let T : ℕ → (H →L[ℂ] H) := fun n => F n • InnerProductSpace.rankOne ℂ (b n) (b n)
  have hn (n : ℕ) : ‖T n‖ = ‖F n‖ := by
    simp [T, norm_smul, InnerProductSpace.norm_rankOne, b.orthonormal.norm_eq_one]
  have hT : Summable T := Summable.of_norm (by simpa only [hn] using hs)
  have eq : (∑' n, T n) = diagMultiplier b F := by
    apply ContinuousLinearMap.ext
    intro x
    have h := hT.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
    change HasSum (fun n => T n x) ((∑' n, T n) x) at h
    have coef (n : ℕ) : inner ℂ (b n) (diagMultiplier b F x) = F n * inner ℂ (b n) x := by
      rw [← b.repr_apply_apply, repr_diagMultiplier, b.repr_apply_apply]
    have hh : HasSum (fun n => T n x) (diagMultiplier b F x) := by
      simpa only [coef, T, smul_apply, InnerProductSpace.rankOne_apply,
        smul_smul, repr_diagMultiplier, b.repr_apply_apply] using
          b.hasSum_repr (diagMultiplier b F x)
    exact h.unique hh
  rw [← eq]
  exact hT.hasSum

open Dirichlet

/-- Squared cell approximation estimate. The individual test vector
lies in the kernel of fixed-cell readout; no shared choice of a minimizing
vector or of cell kernels across different meshes is required. -/
theorem squaredMeshResolvent {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R)
    {m : ℕ} (hm : 0 < m) (B : DirichletEigenbasis U) :
    resolventValue B (m^3) ≤ (CellRellich.cellConstant R m)^2 := by
  obtain ⟨x,hx,hcell⟩ := exists_partialCombination_cells_eq_zero (R := R) (m := m) B
  let z := partialCombination B x
  let J := inclusion U
  let u := J.adjoint z
  let T := resolvent U
  let C := CellRellich.cellConstant R m
  have hC : 0 ≤ C := by dsimp [C, CellRellich.cellConstant]; positivity
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro eq
    apply hx
    funext i
    have ho : Orthonormal ℂ (fun j : Fin (m^3+1) => B.basis j) :=
      B.basis.orthonormal.comp (fun j : Fin (m^3+1) => (j:ℕ)) Fin.val_injective
    exact Fintype.linearIndependent_iff.mp ho.linearIndependent x eq i
  have approxZero : CellRellich.approximant U R m u = 0 := by
    change CellRellich.returnCells U R m (resolventCells U R m z) = 0
    rw [show resolventCells U R m z = 0 from hcell, map_zero]
  have hc : ‖T z‖ ≤ C * ‖u‖ := by
    have hh := (inclusion U - CellRellich.approximant U R m).le_of_opNorm_le
      (CellRellich.norm_error hU hR (CellRellich.testCellEstimate hR hsub) hm) u
    change ‖J u‖ ≤ C * ‖u‖
    simpa only [sub_apply, approxZero, sub_zero] using hh
  have hu : ‖u‖ ^ 2 ≤ ‖z‖ * ‖T z‖ := by
    calc
      _ = Complex.re (inner ℂ z (J (J.adjoint z))) := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact norm_sq_eq_re_inner (𝕜 := ℂ) u
      _ ≤ _ := re_inner_le_norm (𝕜 := ℂ) z (T z)
  have hlo : resolventValue B (m^3) * ‖z‖ ≤ ‖T z‖ := by
    exact resolventValue_mul_norm_le_resolvent_partialCombination B (Nat.zero_lt_succ (m^3)) x
  have hp : 0 < ‖T z‖ := lt_of_lt_of_le (mul_pos (resolventValue_pos ..) hz) hlo
  have hs : ‖T z‖^2 ≤ (C*‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow] at hs
  have hc' : ‖T z‖^2 ≤ C^2*(‖z‖*‖T z‖) := hs.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  rw [pow_two, ← mul_assoc] at hc'
  exact (mul_le_mul_iff_of_pos_right hz).mp
    (hlo.trans ((mul_le_mul_iff_of_pos_right hp).mp hc'))

private theorem cubeBracket (n : ℕ) : ∃ m : ℕ, m^3 ≤ n ∧ n < (m+1)^3 := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨m,h1,h2⟩ := ih
    by_cases h : n+1 < (m+1)^3
    · exact ⟨m, by omega, h⟩
    · have h3 : (m+1)^3 < (m+1+1)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      exact ⟨m+1,not_lt.mp h,by omega⟩

/-- A physical frequency counting bound with the correct dimension three. -/
theorem cubicFrequencyCount {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R)
    (B : DirichletEigenbasis U) (n : ℕ) :
    (n:ℝ) ≤ (12*R)^3 * (Real.sqrt (B.value n))^3 := by
  obtain ⟨m,h1,h2⟩ := cubeBracket n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : n = 0 := by norm_num at h2; omega
    subst n
    simp only [Nat.cast_zero]
    positivity
  · have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hv := B.value_pos n
    have hρ := (resolventValue_antitone B h1).trans (squaredMeshResolvent hU hR hsub hm B)
    change (B.value n)⁻¹ ≤ (3*(2*R)/(m:ℝ))^2 at hρ
    rw [inv_eq_one_div, div_pow, div_le_div_iff₀ hv (pow_pos hm' 2)] at hρ
    have hx := Real.sq_sqrt hv.le
    have hsq : (m:ℝ)^2 ≤ (6*R*Real.sqrt (B.value n))^2 := by
      rw [mul_pow, hx]; nlinarith [hρ]
    have hmle := (sq_le_sq₀ hm'.le (show 0 ≤ 6*R*Real.sqrt (B.value n) by positivity)).mp hsq
    have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
    calc
      (n:ℝ) ≤ ((m:ℝ)+1)^3 := by exact_mod_cast h2.le
      _ ≤ (12*R*Real.sqrt (B.value n))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by ring

/-- Uniform polynomial constant for the high-frequency tail and the
low-frequency count. It is independent of the cutoff and the shift. -/
def countingFactor (A : ℝ) : ℝ :=
  8*A+1 + 64*A^2 * (∑' n : ℕ, 1/(n:ℝ)^2)

/-- Absolute sum of an arbitrary complex sequence with uniformly
decaying Fourier weights and a cubic-frequency counting function.
The sign of the sheet is absorbed into the detuning inequality. -/
theorem absoluteWindowSum {ω s : ℕ → ℝ} {a : ℕ → ℂ} {A K M : ℝ}
    (hA : 0 < A) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hω : ∀ n, 0 ≤ ω n) (hcount : ∀ n : ℕ, (n:ℝ) ≤ A * (ω n)^3)
    (hgap : ∀ n, 2*K < ω n → ω n ≤ 2*|s n|)
    (hdec : ∀ n, (1+|s n|)^6 * ‖a n‖ ≤ M) :
    Summable (fun n => ‖a n‖) ∧ absoluteDiagonal a ≤ countingFactor A * K^3 * M := by
  classical
  let X := A*(2*K)^3
  let N : ℕ := ⌊X⌋₊+1
  let low := fun n : ℕ => if n < N then M else 0
  let tail := fun n : ℕ => (64*A^2*M) * (1/(n:ℝ)^2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have zeroOff (n : ℕ) (hn : n ∉ Finset.range N) : low n = 0 := by
    have hg : ¬ n < N := fun ht => hn (Finset.mem_range.mpr ht)
    simp [low,hg]
  have hlow : Summable low := summable_of_ne_finset_zero zeroOff
  have htail : Summable tail :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  have hsum := hlow.add htail
  have bound (n : ℕ) : ‖a n‖ ≤ low n + tail n := by
    by_cases hn : n < N
    · have hs : 1 ≤ (1+|s n|)^6 := one_le_pow₀ (by linarith [abs_nonneg (s n)])
      have ha : ‖a n‖ ≤ M := (le_mul_of_one_le_left (norm_nonneg _) hs).trans (hdec n)
      have ht : 0 ≤ tail n := by dsimp [tail]; positivity
      simpa [low, hn] using (le_add_of_le_of_nonneg ha ht)
    · have hn' : X < (n:ℝ) := by
        have hh : (N:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
        change ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (n:ℝ) at hh
        rw [Nat.cast_add, Nat.cast_one] at hh
        exact (Nat.lt_floor_add_one X).trans_le hh
      have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt hX hn'
      have hlarge : 2*K < ω n :=
        lt_of_pow_lt_pow_left₀ 3 (hω n) (lt_of_mul_lt_mul_left (hn'.trans_le (hcount n)) hA.le)
      have hwa : ω n ≤ 2*(1+|s n|) := by linarith [hgap n hlarge]
      have hpow := pow_le_pow_left₀ (hω n) hwa 6
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n) (hcount n) 2
      have h2 : (n:ℝ)^2 ≤ (64 * A^2) * (1+|s n|)^6 := by
        calc
          (n:ℝ)^2 ≤ (A*(ω n)^3)^2 := hs
          _ = A^2 * (ω n)^6 := by ring
          _ ≤ A^2 * (2*(1+|s n|))^6 := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
          _ = _ := by ring
      simp only [low, if_neg hn, zero_add]
      dsimp [tail]
      rw [mul_one_div, le_div_iff₀ (pow_pos hn0 2)]
      calc
        ‖a n‖*(n:ℝ)^2 ≤ ‖a n‖*((64*A^2)*(1+|s n|)^6) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (64*A^2)*((1+|s n|)^6*‖a n‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdec n) (by positivity)
  have habs := hsum.of_nonneg_of_le (fun n => norm_nonneg (a n)) bound
  have lowSum : (∑' n, low n) = N*M := by
    rw [tsum_eq_sum zeroOff]
    calc
      ∑ n ∈ Finset.range N, low n = ∑ _n ∈ Finset.range N, M := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [low, if_pos (Finset.mem_range.mp hn)]
      _ = _ := by simp [nsmul_eq_mul]
  have hN : (N:ℝ) ≤ (8*A+1)*K^3 := by
    have h1 := Nat.floor_le hX
    have h3 : 1 ≤ K^3 := one_le_pow₀ hK
    change ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    dsimp [X] at h1
    nlinarith [h1, h3]
  have hT : 0 ≤ 64*A^2 * (∑' n : ℕ, 1/(n:ℝ)^2) := by
    apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun n => by positivity)
  have h3 : 1 ≤ K^3 := one_le_pow₀ hK
  refine ⟨habs, ?_⟩
  unfold absoluteDiagonal
  calc
    _ ≤ ∑' n, (low n + tail n) := habs.tsum_le_tsum bound hsum
    _ = (N:ℝ)*M + (64*A^2*M)*(∑' n : ℕ, 1/(n:ℝ)^2) := by
      rw [hlow.tsum_add htail, lowSum]; simp only [tail, tsum_mul_left]
    _ ≤ countingFactor A * K^3 * M := by
      unfold countingFactor
      have h := mul_le_mul_of_nonneg_right hN hM
      have h' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hT h3) hM
      linarith only [h,h']

/-- On either Dirichlet wave sheet the tested multiplier is
absolutely summable, with cubic shift loss and a fixed derivative
budget. The same bound works on both sheets without any relation between
their tests. No trace is taken on an unbounded cone. -/
theorem dirichlet_sheet_trace_bound {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    {R : ℝ} (hR : 0 < R) (hsub : (U : Set Point) ⊆ Metric.closedBall 0 R)
    (B : DirichletEigenbasis U) (η : 𝓢(ℝ,ℂ)) (k ν : ℝ) (hk : 0 ≤ k)
    {ε : ℝ} (he : |ε| = 1) :
    let a := fun n => angularWindow η (k+ν+ε*Real.sqrt (B.value n))
    Summable (fun n => ‖a n‖) ∧
      absoluteDiagonal a ≤ countingFactor ((12*R)^3) * (1+k+|ν|)^3 * angularBound η 0 6 := by
  let ω := fun n => Real.sqrt (B.value n)
  let K := 1+k+|ν|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg ν]
  have hc : |k+ν| ≤ K := by
    dsimp [K]
    calc
      _ ≤ |k|+|ν| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hk]; linarith
  have hM : 0 ≤ angularBound η 0 6 :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay η 6 0)
  apply absoluteWindowSum (ω := ω) (s := fun n => k+ν+ε*ω n)
    (A := (12*R)^3) (K := K) (by positivity) hK hM (fun n => Real.sqrt_nonneg _)
    (cubicFrequencyCount hU hR hsub B)
  · intro n hn
    have hab := abs_add_le (k+ν+ε*ω n) (-(k+ν))
    have hw : |k+ν+ε*ω n + -(k+ν)| = ω n := by
      rw [show k+ν+ε*ω n + -(k+ν) = ε*ω n by ring,
        abs_mul, he, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hw, abs_neg] at hab
    linarith [hc,hab]
  · intro n; exact angularWindow_decay η 6 _

end HearingTetrahedra.Wave.ForbiddenArc
