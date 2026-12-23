import HearingTetrahedra.HeatPairs.AcuteSingletonInverse
import HearingTetrahedra.HeatPairs.Angular

/-!
# The inverse for the type `triangle false`

The growth rate of the germ of a tetrahedron of type `triangle false` gives the retained dihedral angle, its pole then gives the merged
dihedral angle and the angle of the two edges, and a value away from the pole gives the bisector
azimuth up to exchange of the walls.  The radius and the surface area give the two unordered
pairs of face areas, and the heat edge coefficient excludes the remaining reflection.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp Real InnerProductGeometry
open scoped RealInnerProductSpace BigOperators Topology

/-- Equal growth and equal pole data determine the merged Gram ratio, and the
rescaled merged minor. -/
theorem merged_ratio_eq {n n' P P' q q' D z : ℝ} {g : ℝ} (hn : 0 < n) (hn' : 0 < n')
    (hg : 0 < g) (hg1 : g < 1)
    (hc : q ^ 2 * (g * n) ^ 2 = (n - g * n) * (P * (g * n) - z * D))
    (hc' : q' ^ 2 * (g * n') ^ 2 = (n' - g * n') * (P' * (g * n') - z * D))
    (hq : q ^ 2 * (g * n) = q' ^ 2 * (g * n')) :
    P * n = P' * n' ∧ q ^ 2 * n = q' ^ 2 * n' := by
  have h₁ : 1 - g ≠ 0 := by linarith
  have e : q ^ 2 * n * g ^ 2 = (1 - g) * (P * n * g - z * D) := by
    apply mul_left_cancel₀ hn.ne'
    linear_combination hc
  have e' : q' ^ 2 * n' * g ^ 2 = (1 - g) * (P' * n' * g - z * D) := by
    apply mul_left_cancel₀ hn'.ne'
    linear_combination hc'
  have hqq : q ^ 2 * n = q' ^ 2 * n' := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination hq
  refine ⟨?_, hqq⟩
  apply mul_left_cancel₀ (mul_ne_zero h₁ hg.ne')
  rw [hqq] at e
  linear_combination e' - e

/-- The bisector value determines the azimuth up to exchange of the two walls. -/
theorem bisector_unique {θ a a' : ℝ} (h₁ : π / 2 < θ) (h₂ : θ < π) (ha : 0 < a)
    (ha1 : a < π - θ) (ha' : 0 < a') (ha1' : a' < π - θ)
    (h : π / θ * sin (π * (π / θ)) / (cos (2 * (π / θ) * (π / 2 - a)) - cos (π * (π / θ))) =
      π / θ * sin (π * (π / θ)) / (cos (2 * (π / θ) * (π / 2 - a')) - cos (π * (π / θ)))) :
    a = a' ∨ a + a' = π - θ := by
  have hπ := pi_pos
  have hθ : 0 < θ := by linarith
  have hνθ : π / θ * θ = π := div_mul_cancel₀ _ hθ.ne'
  have hν1 : 1 < π / θ := (one_lt_div hθ).mpr h₂
  have hν2 : π / θ < 2 := (div_lt_iff₀ hθ).mpr (by linarith)
  have hs := (sin_opening_neg hν1 hν2).ne
  generalize π / θ = ν at *
  have hν : 0 < ν := by linarith
  have bounds {b : ℝ} (hb : 0 < b) (hb1 : b < π - θ) :
      2 * π - π * ν < 2 * ν * (π / 2 - b) ∧ 2 * ν * (π / 2 - b) < π * ν := by
    have h₃ := mul_pos hν hb
    have h₄ := mul_lt_mul_of_pos_left hb1 hν
    constructor <;> nlinarith
  have B := bounds ha ha1
  have B' := bounds ha' ha1'
  have hc := (sub_neg.mpr (optical_cosine_lt hν2 B.1 B.2)).ne
  have hc' := (sub_neg.mpr (optical_cosine_lt hν2 B'.1 B'.2)).ne
  have hcos : cos (2 * ν * (π / 2 - a)) = cos (2 * ν * (π / 2 - a')) := by
    rw [div_eq_div_iff hc hc'] at h
    have := mul_left_cancel₀ (mul_ne_zero hν.ne' hs) h
    linarith
  have hlow : 0 < 2 * π - π * ν := by nlinarith
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.mp hcos
  · left
    have h0 : k = 0 := by
      have u : (k : ℝ) < 1 := by
        by_contra! hle
        nlinarith [mul_le_mul_of_nonneg_right hle hπ.le]
      have l : (-1 : ℝ) < k := by
        by_contra! hle
        nlinarith [mul_le_mul_of_nonneg_right hle hπ.le]
      have u' : k < 1 := by exact_mod_cast u
      have l' : -1 < k := by exact_mod_cast l
      omega
    rw [h0, Int.cast_zero, mul_zero, zero_mul, zero_add] at hk
    have := mul_left_cancel₀ (by positivity : 2 * ν ≠ 0) hk
    linarith
  · right
    have h1 : k = 1 := by
      have u : (k : ℝ) < 2 := by
        by_contra! hle
        nlinarith [mul_le_mul_of_nonneg_right hle hπ.le]
      have l : (0 : ℝ) < k := by
        by_contra! hle
        nlinarith [mul_le_mul_of_nonneg_right hle hπ.le]
      have u' : k < 2 := by exact_mod_cast u
      have l' : 0 < k := by exact_mod_cast l
      omega
    rw [h1, Int.cast_one] at hk
    apply mul_left_cancel₀ hν.ne'
    linear_combination -hk / 2 + hνθ

/-- The inclinations of the merged pair and the law of sines. -/
theorem merged_inclinations {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    let a := angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3))
    let b := angle (steps v (σ 3)) (steps v (σ 2) + steps v (σ 3))
    0 < a ∧ 0 < b ∧ a + b = π - dihedral v (σ 2) (σ 3) ∧
      faceArea v (σ 3) * sin (dihedral v (σ 2) (σ 3)) = √(axisSq v σ) * sin a ∧
      faceArea v (σ 2) * sin (dihedral v (σ 2) (σ 3)) = √(axisSq v σ) * sin b := by
  intro a b
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  have hC := faceArea_pos v hv (σ 2)
  have hE := faceArea_pos v hv (σ 3)
  have hz := axisSq_pos hv σ
  have hP := mergedMinor_pos hv σ
  have hne : steps v (σ 3) ≠ 0 := by
    rw [← norm_pos_iff, hn]
    exact hE
  have hsum : a + b = π - dihedral v (σ 2) (σ 3) := by
    rw [dihedral_eq_steps, sub_sub_cancel]
    exact (angle_eq_angle_add_add_angle_add _ hne).symm
  have hZ : ‖steps v (σ 2) + steps v (σ 3)‖ = √(axisSq v σ) := by
    rw [axisSq_eq_merged, eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos]
    · rw [← sq, norm_add_sq_real, hn, hn]
      rfl
    · rw [norm_pos_iff]
      intro h0
      have h := congrArg (fun x : Point => ‖x‖ ^ 2) h0
      simp only [norm_add_sq_real, hn, norm_zero] at h
      rw [axisSq_eq_merged] at hz
      change 0 < faceArea v (σ 2) ^ 2 + 2 * ⟪steps v (σ 2), steps v (σ 3)⟫ + _ at hz
      rw [h] at hz
      norm_num at hz
  have hminor : √(mergedMinor v σ) =
      sin (dihedral v (σ 2) (σ 3)) * (faceArea v (σ 2) * faceArea v (σ 3)) := by
    rw [dihedral_eq_steps, sin_pi_sub, ← hn, ← hn, sin_angle_mul_norm_mul_norm]
    congr 1
    rw [mergedMinor, mergedInner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hn]
    ring
  have ha : sin a * (faceArea v (σ 2) * √(axisSq v σ)) = √(mergedMinor v σ) := by
    rw [← hn, ← hZ, sin_angle_mul_norm_mul_norm]
    congr 1
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hn, mergedMinor,
      mergedInner, real_inner_comm (steps v (σ 2)) (steps v (σ 3))]
    ring
  have hb : sin b * (faceArea v (σ 3) * √(axisSq v σ)) = √(mergedMinor v σ) := by
    rw [← hn, ← hZ, sin_angle_mul_norm_mul_norm]
    congr 1
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hn, mergedMinor,
      mergedInner, real_inner_comm (steps v (σ 2)) (steps v (σ 3))]
    ring
  have hroot := Real.sqrt_pos.mpr hP
  have hzr := Real.sqrt_pos.mpr hz
  have pos {x : ℝ} {y : ℝ} (hy : 0 < y) (hx0 : 0 ≤ x) (h : sin x * y = √(mergedMinor v σ)) :
      0 < x := by
    refine lt_of_le_of_ne hx0 fun h0 => ?_
    rw [← h0, sin_zero, zero_mul] at h
    linarith
  refine ⟨pos (mul_pos hC hzr) (angle_nonneg _ _) ha, pos (mul_pos hE hzr) (angle_nonneg _ _) hb,
    hsum, ?_, ?_⟩
  · apply mul_left_cancel₀ hC.ne'
    linear_combination -ha - hminor
  · apply mul_left_cancel₀ hE.ne'
    linear_combination -hb - hminor

/-- The retained areas have a common product when their sum, resultant, and angle agree. -/
theorem retained_product_eq {A B A' B' j j' z g : ℝ} (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A')
    (hB' : 0 < B') (hj : j < 0) (hj' : j' < 0) (hg1 : g < 1) (hz : z = A ^ 2 + 2 * j + B ^ 2)
    (hz' : z = A' ^ 2 + 2 * j' + B' ^ 2)
    (hG : A ^ 2 * B ^ 2 - j ^ 2 = g * (A ^ 2 * B ^ 2))
    (hG' : A' ^ 2 * B' ^ 2 - j' ^ 2 = g * (A' ^ 2 * B' ^ 2)) (hs : A + B = A' + B') :
    A * B = A' * B' ∧ j = j' := by
  have hk := Real.sqrt_nonneg (1 - g)
  have hk2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - g)
  generalize √(1 - g) = k at *
  have root {x y i : ℝ} (hx : 0 < x) (hy : 0 < y) (hi : i < 0)
      (h : x ^ 2 * y ^ 2 - i ^ 2 = g * (x ^ 2 * y ^ 2)) : i = -(k * (x * y)) := by
    have hsq : (-i) ^ 2 = (k * (x * y)) ^ 2 := by
      linear_combination -h - x ^ 2 * y ^ 2 * hk2
    have := (pow_left_inj₀ (by linarith) (by positivity) two_ne_zero).mp hsq
    linarith
  have ej := root hA hB hj hG
  have ej' := root hA' hB' hj' hG'
  have hp : A * B = A' * B' := by
    apply mul_left_cancel₀ (by positivity : 2 * (1 + k) ≠ 0)
    rw [ej] at hz
    rw [ej'] at hz'
    linear_combination (A + B + (A' + B')) * hs + hz - hz'
  exact ⟨hp, by rw [ej, ej', hp]⟩

/-- Unordered equality of both pairs of areas with a common retained inner
product, volume, and edge coefficient gives a Gram match. -/
theorem gram_of_unordered_pairs {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w) (hE : heatEdge v = heatEdge w)
    (σ τ : Equiv.Perm Face)
    (h₁ : (faceArea v (σ 0) = faceArea w (τ 0) ∧ faceArea v (σ 1) = faceArea w (τ 1)) ∨
      (faceArea v (σ 0) = faceArea w (τ 1) ∧ faceArea v (σ 1) = faceArea w (τ 0)))
    (h₂ : (faceArea v (σ 2) = faceArea w (τ 2) ∧ faceArea v (σ 3) = faceArea w (τ 3)) ∨
      (faceArea v (σ 2) = faceArea w (τ 3) ∧ faceArea v (σ 3) = faceArea w (τ 2)))
    (hj : retainedInner v σ = retainedInner w τ) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  have hentry {z : Face → Point} (hz : AffineIndependent ℝ z) (i j : Face) :
      (areaGram z hz).gram i j = ⟪steps z i, steps z j⟫ := (StrictTie.Outward.outward_inner z i j).symm
  have close (κ : Equiv.Perm Face) (ha : ∀ i, faceArea v (σ i) = faceArea w (τ (κ i)))
      (hg : retainedInner v σ = ⟪steps w (τ (κ 0)), steps w (τ (κ 1))⟫) :
      ∃ ρ : Equiv.Perm Face, ∀ i j,
        ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
    apply outward_gram_of_hull hv hw hV
    apply PairedAreas.congruent_of_paired_areas hv hw hV hE σ (κ.trans τ) ha
    rw [hentry, hentry]
    exact hg
  have hj' : retainedInner v σ = ⟪steps w (τ 1), steps w (τ 0)⟫ := by
    rw [hj, retainedInner, real_inner_comm]
  rcases h₁ with ⟨a₀, a₁⟩ | ⟨a₀, a₁⟩ <;> rcases h₂ with ⟨a₂, a₃⟩ | ⟨a₂, a₃⟩
  · refine close (Equiv.refl _) (fun i => ?_) hj
    fin_cases i
    · exact a₀
    · exact a₁
    · exact a₂
    · exact a₃
  · refine close (Equiv.swap 2 3) (fun i => ?_) hj
    fin_cases i
    · exact a₀
    · exact a₁
    · exact a₂
    · exact a₃
  · refine close (Equiv.swap 0 1) (fun i => ?_) hj'
    fin_cases i
    · exact a₀
    · exact a₁
    · exact a₂
    · exact a₃
  · refine close ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) (fun i => ?_) hj'
    fin_cases i
    · exact a₀
    · exact a₁
    · exact a₂
    · exact a₃

/-- Two tetrahedra of type `triangle false` with the same germ, volume, surface area, radius and edge coefficient have the same Gram matrix of outward area vectors. -/
theorem singleInsertion_gram_of_germ {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {c : ℕ → ℝ} (hvc : SingleInsertionGerm v c)
    (hwc : SingleInsertionGerm w c) (hV : volume v = volume w)
    (hS : surfaceArea v = surfaceArea w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) (hE : heatEdge v = heatEdge w) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  obtain ⟨σ, hσ, hgv⟩ := hvc
  obtain ⟨τ, hτ, hgw⟩ := hwc
  have gv := insertionGeometry_of_singleInsertion hv hσ
  have gw := insertionGeometry_of_singleInsertion hw hτ
  have vv := gv.values hv one_pos
  have vw := gw.values hw one_pos
  rw [← hR] at hgw
  have he := hgv.eventuallyEq (gv.radius_pos hv) hgw
    (fun x => InsertionTerm.profile_neg _ x) (fun x => InsertionTerm.profile_neg _ x)
  let s : Unit → InsertionTerm := fun _ => insertionTerm v 1 σ
  let t : Unit → InsertionTerm := fun _ => insertionTerm w 1 τ
  have hs (i) : (s i).Centered := vv.centered
  have ht (i) : (t i).Centered := vw.centered
  have hsum : (fun x => ∑ i, (s i).profile x) =ᶠ[𝓝[≠] 0] fun x => ∑ j, (t j).profile x := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact he
  have hgrow := profile_sum_growth hs ht hsum
  have hres := profile_sum_residue hs ht hsum vv.centered.pole_pos
  have hval (x : ℝ) (hx : 0 < x) (h₁ : x ≠ (insertionTerm v 1 σ).pole)
      (h₂ : x ≠ (insertionTerm w 1 τ).pole) :
      (insertionTerm v 1 σ).profile x = (insertionTerm w 1 τ).profile x := by
    have h := profile_sum_eq hs ht hsum hx (fun _ => h₁) (fun _ => h₂)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    exact h
  simp only [Finset.univ_unique, Finset.sum_singleton] at hgrow hres
  change (insertionTerm v 1 σ).scale * (insertionTerm v 1 σ).slope =
    (insertionTerm w 1 τ).scale * (insertionTerm w 1 τ).slope at hgrow
  change (if (insertionTerm v 1 σ).pole = (insertionTerm v 1 σ).pole then
    (insertionTerm v 1 σ).residue else 0) =
    (if (insertionTerm w 1 τ).pole = (insertionTerm v 1 σ).pole then
      (insertionTerm w 1 τ).residue else 0) at hres
  have hpole : (insertionTerm w 1 τ).pole = (insertionTerm v 1 σ).pole := by
    by_contra hne
    rw [if_pos rfl, if_neg hne] at hres
    exact vv.centered.residue_pos.ne' hres
  have hr := rawMaximum_congr_of hv hw hV hR
  have hD : volumeMinor v = volumeMinor w := by rw [volumeMinor, volumeMinor, hV]
  have hK := germScale_congr hV hR
  have hKp := gv.germScale_pos hv
  have hrp := gv.rawMaximum_pos hv
  have hDp := volumeMinor_pos hv
  have hGv := retainedMinor_pos hv σ
  have hGw := retainedMinor_pos hw τ
  have hPv := mergedMinor_pos hv σ
  have hPw := mergedMinor_pos hw τ
  have pv (i : Face) := faceArea_pos v hv (σ i)
  have pw (i : Face) := faceArea_pos w hw (τ i)
  have hnv : 0 < faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 :=
    mul_pos (pow_pos (pv 0) 2) (pow_pos (pv 1) 2)
  have hnw : 0 < faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2 :=
    mul_pos (pow_pos (pw 0) 2) (pow_pos (pw 1) 2)
  obtain ⟨g, hg, hgG⟩ : ∃ g, 0 < g ∧
      retainedMinor v σ = g * (faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2) :=
    ⟨retainedMinor v σ / (faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2), div_pos hGv hnv,
      (div_mul_cancel₀ _ hnv.ne').symm⟩
  have hgG' : retainedMinor w τ = g * (faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2) := by
    have e₁ := vv.growth
    have e₂ := vw.growth
    rw [← hgrow, ← hK] at e₂
    have hX := mul_pos vv.centered.scale_pos vv.centered.slope_pos
    generalize (insertionTerm v 1 σ).scale * (insertionTerm v 1 σ).slope = X at *
    rw [hgG] at e₁
    have e₃ : X * g = germScale v := by
      apply mul_right_cancel₀ hnv.ne'
      linear_combination e₁
    apply mul_left_cancel₀ hX.ne'
    linear_combination e₂ - (faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2) * e₃
  have hg1 : g < 1 := by
    have hj2 := pow_pos (neg_pos.mpr gv.retained_neg) 2
    have : retainedMinor v σ < faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 := by
      rw [retainedMinor]
      nlinarith
    rw [hgG] at this
    by_contra! hle
    nlinarith
  have hzv : axisSq v σ = 4 * rawMaximum v ^ 2 * g := by
    have h := gv.circumradius
    rw [hgG] at h
    apply mul_left_cancel₀ hnv.ne'
    linear_combination -h
  have hzw : axisSq w τ = 4 * rawMaximum v ^ 2 * g := by
    have h := gw.circumradius
    rw [hgG', ← hr] at h
    apply mul_left_cancel₀ hnw.ne'
    linear_combination -h
  have hjv : retainedInner v σ ^ 2 = faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2 -
      g * (faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2) := by
    rw [← hgG, retainedMinor]
    ring
  have hjw : retainedInner w τ ^ 2 = faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2 -
      g * (faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2) := by
    rw [← hgG', retainedMinor]
    ring
  have hcv := gv.contact_sq
  have hcw := gw.contact_sq
  rw [hjv, hgG, hzv] at hcv
  rw [hjw, hgG', hzw, ← hD] at hcw
  have hq := vv.pole_sq
  have hq' := vw.pole_sq
  rw [hpole, ← hr, ← hD, hq, hgG, hgG'] at hq'
  obtain ⟨hPn, hqn⟩ := merged_ratio_eq hnv hnw hg hg1 hcv hcw hq'
  -- The merged opening.
  have hoff : (insertionTerm v 1 σ).offset = (insertionTerm w 1 τ).offset := by
    refine (pow_left_inj₀ vv.centered.offset_pos.le vw.centered.offset_pos.le two_ne_zero).mp ?_
    have e₁ := vv.offset_sq
    have e₂ := vw.offset_sq
    apply mul_right_cancel₀ (mul_pos hPv hnv).ne'
    linear_combination (faceArea v (σ 0) ^ 2 * faceArea v (σ 1) ^ 2) * e₁ + hqn -
      (faceArea w (τ 0) ^ 2 * faceArea w (τ 1) ^ 2) * e₂ -
      (insertionTerm w 1 τ).offset ^ 2 * hPn
  have hθv := dihedral_mem_Ioo v hv (σ 2) (σ 3) (σ.injective.ne (by decide))
  have hθw := dihedral_mem_Ioo w hw (τ 2) (τ 3) (τ.injective.ne (by decide))
  have hopen : (insertionTerm v 1 σ).opening = (insertionTerm w 1 τ).opening := by
    have e₁ := arctan_offset vv.centered.opening_gt
    have e₂ := arctan_offset vw.centered.opening_gt
    rw [← vv.centered.offset_eq, hoff] at e₁
    rw [← vw.centered.offset_eq] at e₂
    have h : π / (insertionTerm v 1 σ).opening = π / (insertionTerm w 1 τ).opening := by
      linarith
    have h₁ : (insertionTerm v 1 σ).opening ≠ 0 := by linarith [vv.centered.opening_gt]
    have h₂ : (insertionTerm w 1 τ).opening ≠ 0 := by linarith [vw.centered.opening_gt]
    rw [div_eq_div_iff h₁ h₂] at h
    exact (mul_left_cancel₀ pi_pos.ne' h).symm
  have hθ : dihedral v (σ 2) (σ 3) = dihedral w (τ 2) (τ 3) := by
    have h : π / dihedral v (σ 2) (σ 3) = π / dihedral w (τ 2) (τ 3) := hopen
    rw [div_eq_div_iff hθv.1.ne' hθw.1.ne'] at h
    exact (mul_left_cancel₀ pi_pos.ne' h).symm
  have hslope : (insertionTerm v 1 σ).slope = (insertionTerm w 1 τ).slope := by
    have e : 2 * (insertionTerm v 1 σ).offset / (insertionTerm v 1 σ).slope =
        2 * (insertionTerm w 1 τ).offset / (insertionTerm w 1 τ).slope := hpole.symm
    rw [hoff, div_eq_div_iff vv.centered.slope_pos.ne' vw.centered.slope_pos.ne'] at e
    exact (mul_left_cancel₀ (mul_pos two_pos vw.centered.offset_pos).ne' e).symm
  have hscale : (insertionTerm v 1 σ).scale = (insertionTerm w 1 τ).scale := by
    rw [hslope] at hgrow
    exact mul_right_cancel₀ vw.centered.slope_pos.ne' hgrow
  have hvalue : (insertionTerm v 1 σ).value = (insertionTerm w 1 τ).value := by
    have hp := vv.centered.pole_pos
    have h := hval ((insertionTerm v 1 σ).pole + 1) (by linarith) (by linarith)
      (by rw [hpole]; linarith)
    rw [InsertionTerm.profile, InsertionTerm.profile, hscale, hoff, hslope, hopen] at h
    have := mul_left_cancel₀ vw.centered.scale_pos.ne' h
    linarith
  -- The merged areas.
  obtain ⟨a₁, b₁, s₁, l₁, m₁⟩ := merged_inclinations hv σ
  obtain ⟨a₂, b₂, s₂, l₂, m₂⟩ := merged_inclinations hw τ
  have hzz : axisSq v σ = axisSq w τ := hzv.trans hzw.symm
  have hsin := (sin_dihedral_pos w hw (τ 2) (τ 3) (τ.injective.ne (by decide))).ne'
  rw [hθ] at s₁
  rw [hθ, hzz] at l₁ m₁
  have hb := gw.dihedral_gt hw
  have hbis := bisector_unique hb hθw.2 a₁ (by linarith) a₂ (by linarith) (by
    have h := hvalue
    simp only [insertionTerm, hθ] at h
    exact h)
  have hmerged : (faceArea v (σ 2) = faceArea w (τ 2) ∧ faceArea v (σ 3) = faceArea w (τ 3)) ∨
      (faceArea v (σ 2) = faceArea w (τ 3) ∧ faceArea v (σ 3) = faceArea w (τ 2)) := by
    rcases hbis with e | e
    · left
      have e' : angle (steps v (σ 3)) (steps v (σ 2) + steps v (σ 3)) =
          angle (steps w (τ 3)) (steps w (τ 2) + steps w (τ 3)) := by linarith
      rw [e] at l₁
      rw [e'] at m₁
      exact ⟨mul_right_cancel₀ hsin (m₁.trans m₂.symm), mul_right_cancel₀ hsin (l₁.trans l₂.symm)⟩
    · right
      have e₁ : angle (steps v (σ 2)) (steps v (σ 2) + steps v (σ 3)) =
          angle (steps w (τ 3)) (steps w (τ 2) + steps w (τ 3)) := by linarith
      have e₂ : angle (steps v (σ 3)) (steps v (σ 2) + steps v (σ 3)) =
          angle (steps w (τ 2)) (steps w (τ 2) + steps w (τ 3)) := by linarith
      rw [e₁] at l₁
      rw [e₂] at m₁
      exact ⟨mul_right_cancel₀ hsin (m₁.trans l₂.symm), mul_right_cancel₀ hsin (l₁.trans m₂.symm)⟩
  -- The retained areas.
  have hsumA : faceArea v (σ 0) + faceArea v (σ 1) = faceArea w (τ 0) + faceArea w (τ 1) := by
    have e₁ := relabelled_area_sum v σ
    have e₂ := relabelled_area_sum w τ
    rcases hmerged with ⟨x, y⟩ | ⟨x, y⟩ <;> linarith
  obtain ⟨hprod, hj⟩ := retained_product_eq (pv 0) (pv 1) (pw 0) (pw 1) gv.retained_neg
    gw.retained_neg hg1 hzv.symm (hzw.symm : _ = axisSq w τ) hgG hgG' hsumA
  exact gram_of_unordered_pairs hv hw hV hE σ τ
    (AreaNormals.PairedGram.same_sum_product _ _ _ _ hsumA hprod) hmerged hj

end HearingTetrahedra.HeatPairs
