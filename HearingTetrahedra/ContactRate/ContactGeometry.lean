import HearingTetrahedra.Rigidity.Radius
import HearingTetrahedra.ContactTypes.IntrinsicSupport
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Variance and contact slack of a cumulative row

The gap variables are durations, not simplex coordinates. The physical rows
are divided by three times the volume exactly once, before using bridge time.
-/

noncomputable section

namespace HearingTetrahedra.ContactRate

open TetraGram CumulativeOrders ContactTypes
open scoped BigOperators RealInnerProductSpace

/-- The centered Gaussian exponent of four steps with gap durations `g`. -/
def gapExponent (p : Fin 4 → Point) (g : Fin 4 → ℝ) (N : ℝ) : ℝ :=
  (∑ i, g i * ‖p i‖ ^ 2) - ‖mean p g‖ ^ 2 / N

/-- The deficit from the enclosing radius splits into a linear slack and the
square of the displacement from the center weights. -/
theorem gapVariance_eq (p : Fin 4 → Point) (g w : Fin 4 → ℝ) {N R : ℝ}
    (hN : 0 < N) (hg : ∑ i, g i = N) :
    gapExponent p g N =
      N * R ^ 2 - (∑ i, g i * (R ^ 2 - ‖p i - mean p w‖ ^ 2)) -
      ‖mean p (fun i => g i - N * w i)‖ ^ 2 / N := by
  let a := mean p w
  have ht (i : Fin 4) :
      g i * ‖p i - a‖ ^ 2 =
        g i * ‖p i‖ ^ 2 + g i * ‖a‖ ^ 2 - 2 * ⟪g i • p i, a⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  have hs : (∑ i, g i * ‖p i - a‖ ^ 2) =
      (∑ i, g i * ‖p i‖ ^ 2) + N * ‖a‖ ^ 2 - 2 * ⟪mean p g, a⟫ := by
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hg, ← sum_inner, mean]
  have hd : mean p (fun i => g i - N * w i) = mean p g - N • a := by
    simp only [a, mean, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  change gapExponent p g N =
    N * R ^ 2 - (∑ i, g i * (R ^ 2 - ‖p i - a‖ ^ 2)) -
    ‖mean p (fun i => g i - N * w i)‖ ^ 2 / N
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg, hs]
  rw [hd, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hN, gapExponent]
  field_simp [hN.ne']
  ring

/-- The four-point barycentric map is bounded below on zero-mass
perturbations. The constant depends on the row but not on the perturbation. -/
theorem affineGap_coercive {p : Fin 4 → Point} (hp : AffineIndependent ℝ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : Fin 4 → ℝ, (∑ i, h i) = 0 →
      c * (∑ i, (h i) ^ 2) ≤ ‖mean p h‖ ^ 2 := by
  classical
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Point × ℝ :=
    { toFun := fun h => (mean p h, ∑ i, h i)
      map_add' := by
        intro h u
        apply Prod.ext
        · change mean p (h + u) = mean p h + mean p u
          simp only [mean, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        · change (∑ i, (h i + u i)) = (∑ i, h i) + ∑ i, u i
          rw [Finset.sum_add_distrib]
      map_smul' := by
        intro r h
        apply Prod.ext
        · change (∑ i, (r * h i) • p i) = r • ∑ i, h i • p i
          simp only [mul_smul, Finset.smul_sum]
        · change (∑ i, r * h i) = r * ∑ i, h i
          rw [Finset.mul_sum] }
  have hz (h : Fin 4 → ℝ) (hh : L h = 0) : h = 0 := by
    have hm : mean p h = 0 := congrArg Prod.fst hh
    have ht : (∑ i, h i) = 0 := congrArg Prod.snd hh
    have hw : Finset.univ.weightedVSub p h = 0 := by
      simpa only [Finset.weightedVSub_eq_linear_combination Finset.univ ht, mean] using hm
    exact funext (fun i => hp Finset.univ h ht hw i (Finset.mem_univ i))
  have hinj : Function.Injective L := by
    intro a b hab
    exact sub_eq_zero.mp (hz (a - b) (by rw [map_sub, hab, sub_self]))
  obtain ⟨K, hK, hL⟩ := L.injective_iff_antilipschitz.mp hinj
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨1 / (4 * (K : ℝ)^2), by positivity, ?_⟩
  intro h ht
  have hnorm : ‖h‖ ≤ (K : ℝ) * ‖mean p h‖ := by
    have h' := hL.le_mul_dist h 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h'
    change ‖h‖ ≤ (K : ℝ) * ‖(mean p h, ∑ i, h i)‖ at h'
    simpa only [ht, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using h'
  have hcoord (i : Fin 4) : (h i)^2 ≤ ((K : ℝ) * ‖mean p h‖)^2 := by
    have h' : |h i| ≤ (K : ℝ) * ‖mean p h‖ := (norm_le_pi_norm h i).trans hnorm
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hall : (∑ i, (h i)^2) ≤ 4 * ((K : ℝ) * ‖mean p h‖)^2 := by
    calc
      _ ≤ ∑ _i : Fin 4, ((K : ℝ) * ‖mean p h‖)^2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 4 * (K : ℝ)^2)]
  nlinarith only [hall]

/-- A cumulative row in bridge coordinates, obtained from physical area vectors. -/
def normalizedPoints (v : Face → Point) (k : Fin 3) (i : Face) : Point :=
  (3 * volume v)⁻¹ • points v k i

/-- The minimum radius of one row in bridge coordinates. -/
def normalizedRadius (v : Face → Point) (k : Fin 3) : ℝ :=
  (certificate v k).radius / (3 * volume v)

/-- An arbitrary physical row stays affinely independent in bridge units. -/
theorem normalizedPoints_independent (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    AffineIndependent ℝ (normalizedPoints v k) := by
  let F : Point →ₗ[ℝ] Point := (3 * volume v) • LinearMap.id
  have hV : 3 * volume v ≠ 0 := (mul_pos three_pos (volume_pos v hv)).ne'
  apply AffineIndependent.of_comp F.toAffineMap
  have he : F.toAffineMap ∘ normalizedPoints v k = points v k := by
    funext i
    change (3 * volume v) • ((3 * volume v)⁻¹ • points v k i) = points v k i
    rw [smul_smul, mul_inv_cancel₀ hV, one_smul]
  rw [he]
  exact points_affineIndependent v hv k

/-- Normalizing every point commutes with taking a linear combination. -/
theorem normalized_mean (v : Face → Point) (k : Fin 3) (w : Face → ℝ) :
    mean (normalizedPoints v k) w = (3 * volume v)⁻¹ • mean (points v k) w := by
  unfold mean normalizedPoints
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

/-- The squared radial slack in the certificate of one normalized row. -/
def radialSlack (v : Face → Point) (k : Fin 3) (i : Face) : ℝ :=
  normalizedRadius v k ^ 2 -
    ‖normalizedPoints v k i - mean (normalizedPoints v k) (certificate v k).weight‖ ^ 2

/-- Squared slacks are scaled by the inverse square of three times volume. -/
theorem radialSlack_eq (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) (i : Face) :
    radialSlack v k i = ((3 * volume v)⁻¹)^2 *
      ((certificate v k).radius^2 - ‖points v k i - mean (points v k) (certificate v k).weight‖^2) := by
  have h : 0 < (3 * volume v)⁻¹ := inv_pos.mpr (mul_pos three_pos (volume_pos v hv))
  rw [radialSlack, normalized_mean, normalizedPoints, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos h, normalizedRadius, div_eq_mul_inv]
  ring

/-- Contact is tested against the attained minimum ball, without positivity of its weight. -/
theorem radialSlack_eq_zero_iff (v : Face → Point) (hv : AffineIndependent ℝ v)
    (k : Fin 3) (i : Face) :
    radialSlack v k i = 0 ↔
      ‖points v k i - mean (points v k) (certificate v k).weight‖ = (certificate v k).radius := by
  rw [radialSlack_eq v hv, mul_eq_zero]
  have hs : ((3 * volume v)⁻¹)^2 ≠ 0 := by
    have := volume_pos v hv
    positivity
  rw [or_iff_right hs, sub_eq_zero]
  constructor
  · intro he
    have hbound := (certificate v k).encloses i
    exact (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hbound)).mp he.symm
  · intro he
    rw [he]

/-- The slack terms are nonnegative for every row. -/
theorem radialSlack_nonneg (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) (i : Face) :
    0 ≤ radialSlack v k i := by
  rw [radialSlack_eq v hv]
  apply mul_nonneg (sq_nonneg _)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ((certificate v k).encloses i) 2)

/-- The radius of a maximizing row is the global radius in bridge units. -/
theorem normalizedRadius_winner {v : Face → Point} {k : Fin 3} (hk : k ∈ winners v) :
    normalizedRadius v k = Rigidity.cumulativeRadius v := by
  classical
  have h : ∀ j, (certificate v j).radius ≤ (certificate v k).radius := by
    simpa only [winners, Finset.mem_filter, Finset.mem_univ, true_and] using hk
  have hu : (certificate v k).radius ≤ Rigidity.rawCumulativeRadius v := by
    unfold Rigidity.rawCumulativeRadius
    fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have he : (certificate v k).radius = Rigidity.rawCumulativeRadius v :=
    le_antisymm hu (max_le (h 0) (max_le (h 1) (h 2)))
  exact congrArg (fun r : ℝ => r / (3 * volume v)) he

/-- The physical four-contact predicate says exactly that one maximizing normalized
row has four zeros of the radial slack. -/
theorem fourOn_iff_zero_slack (v : Face → Point) (hv : AffineIndependent ℝ v) :
    FourOn v ↔ ∃ k ∈ winners v, ∀ i, radialSlack v k i = 0 := by
  constructor
  · rintro ⟨k, hk, ht⟩
    exact ⟨k, hk, fun i => (radialSlack_eq_zero_iff v hv k i).2 (ht i)⟩
  · rintro ⟨k, hk, ht⟩
    exact ⟨k, hk, fun i => (radialSlack_eq_zero_iff v hv k i).1 (ht i)⟩

/-- The exact finite covariance identity for the cumulative points. -/
theorem normalized_gapVariance (v : Face → Point) (k : Fin 3) (g : Face → ℝ) {N : ℝ}
    (hN : 0 < N) (hg : ∑ i, g i = N) :
    gapExponent (normalizedPoints v k) g N = N * normalizedRadius v k ^ 2 -
      (∑ i, g i * radialSlack v k i) -
      ‖mean (normalizedPoints v k) (fun i => g i - N * (certificate v k).weight i)‖ ^ 2 / N :=
  gapVariance_eq _ _ _ hN hg

/-- A positive quadratic loss on the zero-sum hyperplane of one row. -/
theorem normalized_gap_coercive (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : Face → ℝ, (∑ i, h i) = 0 →
      c * (∑ i, (h i)^2) ≤ ‖mean (normalizedPoints v k) h‖ ^ 2 :=
  affineGap_coercive (normalizedPoints_independent v hv k)

end HearingTetrahedra.ContactRate
