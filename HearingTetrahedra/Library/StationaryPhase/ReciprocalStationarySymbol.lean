import HearingTetrahedra.Library.StationaryPhase.DiagonalMoments
import HearingTetrahedra.Library.StationaryPhase.FrequencySymbol

/-! # Differentiated remainders with one common family of coefficients

This file concerns the regular dual factor after the diagonal Fourier transform.
The homogeneous prefactor K^b is included, but no signature-dependent constant
is inserted: that constant belongs to the independent Fresnel transform. -/

noncomputable section
open Filter MeasureTheory Complex Real
open scoped Topology ContDiff SchwartzMap BigOperators
namespace HearingTetrahedra.StationaryPhase.DiagonalMoments
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A shifted finite Taylor polynomial of a coefficient sequence. -/
private def jetPoly (c : ℕ → ℂ) (n j : ℕ) (t : ℝ) : ℂ :=
  ∑ l ∈ Finset.range n, ((t : ℂ)^l / (l.factorial:ℂ))*c (l+j)

/-- Differentiation shifts a Taylor polynomial and its coefficient sequence. -/
private theorem jetPoly_deriv (c : ℕ → ℂ) (n j : ℕ) (t : ℝ) :
    HasDerivAt (jetPoly c n j) (jetPoly c (n-1) (j+1) t) t := by
  cases n with
  | zero =>
    have h₀ : jetPoly c 0 j = fun _ => 0 := by
      funext u
      simp [jetPoly]
    have h₁ : jetPoly c (0-1) (j+1) t = 0 := by simp [jetPoly]
    rw [h₀, h₁]
    exact hasDerivAt_const t (0:ℂ)
  | succ n =>
    have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) (1:ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    let f (l : ℕ) (u : ℝ) := ((u:ℂ)^(l+1) / ((l+1).factorial:ℂ))*c ((l+1)+j)
    have hd l : HasDerivAt (f l)
        (((t:ℂ)^l / (l.factorial:ℂ))*c (l+(j+1))) t := by
      apply ((((ht.pow (l+1)).div_const ((l+1).factorial:ℂ)).mul_const (c ((l+1)+j)))).congr_deriv
      rw [show (l+1)+j=l+(j+1) by omega, Nat.factorial_succ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_one]
      have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      have hf : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
      field_simp
    have eq : jetPoly c (n+1) j = fun u => (∑ l ∈ Finset.range n, f l u) + c j := by
      funext u
      simp [jetPoly, Finset.sum_range_succ', f]
    rw [eq]
    simpa [jetPoly] using (HasDerivAt.fun_sum (u := Finset.range n) (fun l _ => hd l)).add_const (c j)

/-- Iterated differentiation shifts the coefficient sequence repeatedly. -/
private theorem jetPoly_iter (c : ℕ → ℂ) (n j : ℕ) :
    iteratedDeriv j (jetPoly c n 0) = jetPoly c (n-j) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(jetPoly_deriv c (n-j) j t).deriv]
    rw [show n - j - 1 = n - (j+1) by omega]

/-- The quadratic oscillatory pairing is smooth in the frequency variable. -/
theorem pair_contDiff (d : ι → ℝ) (g : SchwartzMap E ℂ) :
    ContDiff ℝ ∞ (pair (quad d) g) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _ t
  rw [iterated_diag_pair]
  let v (x : E) : ℂ := I * (quad d x : ℂ)
  let F (j : ℕ) (u : ℝ) (x : E) := Complex.exp ((u:ℂ)*v x) * (v x ^ j * g x)
  let A := ∑ i, |d i|
  have cv : Continuous v := by unfold v quad; fun_prop
  have bound x : ‖v x‖ ≤ A * ‖x‖^2 := by
    simp only [v, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold quad A
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_pow, ← Real.norm_eq_abs (x i)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2) (abs_nonneg _)
  have hi j : Integrable (fun x => v x ^ j * g x) := by
    apply ((g.integrable_pow_mul volume (2*j)).const_mul (A^j)).mono'
    · exact ((cv.pow j).mul g.continuous).aestronglyMeasurable
    · exact .of_forall fun x => by
        rw [norm_mul, norm_pow]
        calc
          _ ≤ (A * ‖x‖^2)^j * ‖g x‖ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (bound x) j) (norm_nonneg _)
          _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have nc j u x : ‖F j u x‖ = ‖v x^j * g x‖ := by
    have z : ((u:ℂ)*v x).re = 0 := by simp [v, Complex.mul_re, Complex.mul_im]
    simp [F, Complex.norm_exp, z]
  have cf j u : Continuous (F j u) := by unfold F; fun_prop
  have hfd (u : ℝ) (x : E) : HasDerivAt (fun w => F m w x) (F (m+1) u x) u := by
    have ht : HasDerivAt (fun w : ℝ => (w:ℂ)) (1:ℂ) u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    apply (((ht.mul_const (v x)).cexp).mul_const (v x^m * g x)).congr_deriv
    simp only [F, pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F m) (F' := F (m+1)) (s := Set.univ)
    (bound := fun x : E => ‖v x ^ (m+1) * g x‖) (μ := volume) (x₀ := t)
    Filter.univ_mem (.of_forall fun u => (cf m u).aestronglyMeasurable)
    ((hi m).norm.mono' (cf m t).aestronglyMeasurable (.of_forall fun x => (nc m t x).le))
    (cf (m+1) t).aestronglyMeasurable (.of_forall fun x u _ => (nc (m+1) u x).le)
    (hi (m+1)).norm (.of_forall fun x u _ => hfd u x)).2.differentiableAt

/-- Each of the r differentiated residual bounds uses the coefficients of exactly
the original (undifferentiated) Taylor polynomial. The order N and r may be zero
or may satisfy r>N. The same number C serves every parameter and K≥1. Taking
b=-dim/2 gives the stationary symbol order. -/
theorem uniform_reciprocal_symbol (d : ι → ℝ) {P : Type*} [TopologicalSpace P]
    {S : Set P} (hS : IsCompact S) {g : P → SchwartzMap E ℂ} (hg : ContinuousOn g S)
    (b : ℝ) (N r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ K : ℝ, 1 ≤ K →
      ‖iteratedDeriv r (fun k : ℝ => ((k^b : ℝ):ℂ) *
        (pair (quad d) (g p) k⁻¹ - ∑ j ∈ Finset.range N,
          (((k⁻¹ : ℝ):ℂ)^j / (j.factorial:ℂ)) * rawMoment (quad d) (g p) j)) K‖ ≤
        C * K^(b-(N:ℝ)-r) := by
  let c (p : S) := rawMoment (quad d) (g p)
  let F (p : S) := pair (quad d) (g p) - jetPoly (c p) N 0
  have sp p : ContDiff ℝ ∞ (jetPoly (c p) N 0) := by
    unfold jetPoly
    exact ContDiff.sum (fun l _ =>
      ((Complex.ofRealCLM.contDiff.pow l).div_const _).mul contDiff_const)
  have hs p : ContDiff ℝ ∞ (F p) := (pair_contDiff d (g p)).sub (sp p)
  have hp (j : ℕ) (_ : j ≤ r) : ∃ A : ℝ, 0 ≤ A ∧ ∀ p : S, ∀ K : ℝ, 1 ≤ K →
      ‖iteratedDeriv j (F p) K⁻¹‖ ≤ A * K^((j:ℝ)-(N:ℝ)) := by
    obtain ⟨A,hA,h⟩ := uniform_diag_taylor d hS hg j (N-j)
    refine ⟨A,hA,fun p K hK => ?_⟩
    have kpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have he : (-((N-j : ℕ):ℝ)) ≤ (j:ℝ)-(N:ℝ) := by
      by_cases hj : j ≤ N
      · rw [Nat.cast_sub hj]; linarith
      · have hx : N ≤ j := by omega
        rw [Nat.sub_eq_zero_of_le hx, Nat.cast_zero, neg_zero]
        exact sub_nonneg.mpr (by exact_mod_cast hx)
    have hk : |K⁻¹|^(N-j) ≤ K^((j:ℝ)-(N:ℝ)) := by
      rw [abs_of_pos (inv_pos.mpr kpos), inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg kpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hK he
    change ‖iteratedDeriv j (pair (quad d) (g p) - jetPoly (c p) N 0) K⁻¹‖ ≤ _
    rw [iteratedDeriv_sub
      (contDiff_infty.mp (pair_contDiff d (g p)) j).contDiffAt (contDiff_infty.mp (sp p) j).contDiffAt,
      jetPoly_iter]
    exact (h p p.property K⁻¹).trans (mul_le_mul_of_nonneg_left hk hA)
  obtain ⟨C,hC,h⟩ := FrequencySymbol.weighted_estimate r b (N:ℝ) F hs hp
  refine ⟨C,hC,fun p hp K hK => ?_⟩
  have e : FrequencySymbol.weighted b (F ⟨p,hp⟩) = fun k : ℝ => ((k^b : ℝ):ℂ) *
      (pair (quad d) (g p) k⁻¹ - ∑ j ∈ Finset.range N,
        (((k⁻¹ : ℝ):ℂ)^j / (j.factorial:ℂ)) * rawMoment (quad d) (g p) j) := by
    funext k
    simp only [FrequencySymbol.weighted, F, jetPoly, c, Pi.sub_apply, Nat.add_zero]
  have this := h (⟨p,hp⟩ : S) K hK
  rwa [e] at this

end HearingTetrahedra.StationaryPhase.DiagonalMoments
