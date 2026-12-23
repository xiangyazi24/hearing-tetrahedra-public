import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundaryPartition
import HearingTetrahedra.Wave.ImageEvaluation.ImageBoundaryPlanar

/-!
# Image rays of silent carriers visit the interior

A ray of a silent carrier that follows the image law does not lie on the boundary at all times.
For shapes without diametral winners such a ray would lie in one face and meet its three sides, and
the bounds for the altitudes and the widths exclude its length. For partition shapes all visited
edges have right openings, so the ray would never leave a face.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.OrbitCover hiding grad_ne_zero
open HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.ContactTypes (SupportLabel)

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {y : Path}

/-- The path visits all faces, in terms of the barycentric coordinates. -/
private theorem visits (hv : AffineIndependent ℝ v) (hL : 0 < L) (hy : PeriodicRay v L y)
    (i : Face) : ∃ t, bary v i (y t) = 0 := by
  obtain ⟨t, ht⟩ := exists_mem_faces_of_periodicRay hv hL hy i
  exact ⟨t, mem_faces.mp ht⟩

/-- A boundary ray of period at most twice the altitudes and the widths visits no vertex. -/
private theorem not_vertex (hv : AffineIndependent ℝ v) (hL : 0 < L) (hy : PeriodicRay v L y)
    (h1 : ∀ i, ‖grad v i‖ ^ 2 ≤ 4 / L ^ 2)
    (h2 : ∀ i j, i ≠ j → ‖grad v i + grad v j‖ ^ 2 ≤ 4 / L ^ 2)
    (hbd : ∀ t, ∃ k, bary v k (y t) = 0) (t : ℝ) (j : Face) : y t ≠ v j := by
  intro ht
  obtain ⟨s, hs⟩ := visits hv hL hy j
  set q := y s with hq
  have hbv (k : Face) : bary v k (v j) = if k = j then 1 else 0 := bary_vertex v hv k j
  have hw1 : ⟪grad v j, v j - q⟫ = 1 := by rw [← bary_sub, hbv, if_pos rfl, hs, sub_zero]
  have hlow {g : Point} (hg : ⟪g, v j - q⟫ = 1) (hn : ‖g‖ ^ 2 ≤ 4 / L ^ 2) :
      L / 2 ≤ dist (v j) q := by
    have h3 := real_inner_le_norm g (v j - q)
    rw [hg, ← dist_eq_norm] at h3
    have h4 : ‖g‖ * L ≤ 2 := by
      rw [le_div_iff₀ (by positivity)] at hn
      nlinarith [mul_nonneg (norm_nonneg g) hL.le]
    nlinarith [dist_nonneg (x := v j) (y := q)]
  have hhalf : dist (v j) q ≤ L / 2 := by
    rw [← ht]
    exact dist_le_half_period hL hy t s
  obtain ⟨m, hm⟩ := exists_midpoint hL hy (s := t) (t := s) (by
    rw [ht]
    exact hlow hw1 (h1 j))
  obtain ⟨c, hc⟩ := hbd m
  rw [hm, bary_midpoint, ht, ← hq, hbv] at hc
  have hcj : c ≠ j := by
    rintro rfl
    rw [if_pos rfl, hs] at hc
    norm_num at hc
  rw [if_neg hcj] at hc
  have hcq : bary v c q = 0 := by linarith
  have hw2 : ⟪grad v c, v j - q⟫ = 0 := by rw [← bary_sub, hbv, if_neg hcj, hcq, sub_zero]
  have hw3 : ⟪grad v j + (1 / 2 : ℝ) • grad v c, v j - q⟫ = 1 := by
    rw [inner_add_left, real_inner_smul_left, hw1, hw2]
    ring
  have h3 := real_inner_le_norm (grad v j + (1 / 2 : ℝ) • grad v c) (v j - q)
  rw [hw3, ← dist_eq_norm] at h3
  have h4 : ‖grad v j + (1 / 2 : ℝ) • grad v c‖ ^ 2 < 4 / L ^ 2 := by
    have h5 : 0 < ‖grad v c‖ ^ 2 := pow_pos (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv c)) 2
    have h6 := h2 j c hcj.symm
    have h7 := h1 j
    rw [norm_add_sq_real] at h6
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  have h5 : ‖grad v j + (1 / 2 : ℝ) • grad v c‖ * L < 2 := by
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [mul_nonneg (norm_nonneg (grad v j + (1 / 2 : ℝ) • grad v c)) hL.le]
  nlinarith [mul_le_mul_of_nonneg_left hhalf (norm_nonneg (grad v j + (1 / 2 : ℝ) • grad v c))]

/-- Without vertices no three coordinates vanish. -/
private theorem not_three (hv : AffineIndependent ℝ v) (hvert : ∀ t j, y t ≠ v j) {t : ℝ}
    {a b c : Face} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : bary v a (y t) = 0)
    (h2 : bary v b (y t) = 0) : bary v c (y t) ≠ 0 := by
  intro h3
  have h4 : ({a, b, c} : Finset Face) ⊆ contactFaces v (y t) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    exacts [mem_contactFaces.mpr h1, mem_contactFaces.mpr h2, mem_contactFaces.mpr h3]
  have h5 := Finset.card_le_card h4
  rw [Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩] at h5
  obtain ⟨m, hm⟩ := exists_vertex_of_three_le_card hv h5
  exact hvert t m hm

/-- A boundary ray of period at most twice the widths does not visit two opposite edges. -/
private theorem not_opposite (hv : AffineIndependent ℝ v) (hL : 0 < L) (hy : PeriodicRay v L y)
    (h2 : ∀ i j, i ≠ j → ‖grad v i + grad v j‖ ^ 2 ≤ 4 / L ^ 2)
    (hbd : ∀ t, ∃ k, bary v k (y t) = 0) (hvert : ∀ t j, y t ≠ v j) {a b c d : Face}
    (f : Four a b c d) (hab : Meets v y a b) : ¬ Meets v y c d := by
  rintro ⟨t, hc, hd⟩
  obtain ⟨s, ha, hb⟩ := hab
  have hsum := bary_sum v (y t)
  rw [sum_four_eq f, hc, hd, add_zero, add_zero] at hsum
  have h1 : ⟪grad v a + grad v b, y t - y s⟫ = 1 := by
    rw [inner_add_left, ← bary_sub, ← bary_sub, ha, hb]
    linarith
  have h3 := real_inner_le_norm (grad v a + grad v b) (y t - y s)
  rw [h1, ← dist_eq_norm, dist_comm] at h3
  have h4 := h2 a b f.ab
  have h5 : ‖grad v a + grad v b‖ * L ≤ 2 := by
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith [mul_nonneg (norm_nonneg (grad v a + grad v b)) hL.le]
  obtain ⟨m, hm⟩ := exists_midpoint hL hy (s := s) (t := t) (by
    nlinarith [dist_nonneg (x := y s) (y := y t)])
  obtain ⟨e, he⟩ := hbd m
  rw [hm, bary_midpoint] at he
  have p1 := PeriodicRay.inside hy s e
  have p2 := PeriodicRay.inside hy t e
  have e1 : bary v e (y s) = 0 := by linarith
  have e2 : bary v e (y t) = 0 := by linarith
  rcases f.cases e with rfl | rfl | rfl | rfl
  · exact not_three hv hvert f.cd f.ac.symm f.ad.symm hc hd e2
  · exact not_three hv hvert f.cd f.bc.symm f.bd.symm hc hd e2
  · exact not_three hv hvert f.ab f.ac f.bc ha hb e1
  · exact not_three hv hvert f.ab f.ad f.bd ha hb e1

/-- An image angle that is neither `π` nor `π / 3` has cosine zero or at least the cosine of
`π / 4`. -/
private theorem inner_of_image_angle (hv : AffineIndependent ℝ v) {i k : Face} (hik : i ≠ k)
    (h : ImageAngle (dihedral v k i))
    (h3 : 2 * ⟪grad v k, grad v i⟫ ≠ -(‖grad v k‖ * ‖grad v i‖)) :
    ⟪grad v i, grad v k⟫ = 0 ∨ (⟪grad v i, grad v k⟫ < 0 ∧
      ‖grad v i‖ ^ 2 * ‖grad v k‖ ^ 2 ≤ 2 * ⟪grad v i, grad v k⟫ ^ 2) := by
  obtain ⟨n, hn, he⟩ := h
  have hπ := Real.pi_pos
  have hk : 0 < ‖grad v k‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv k)
  have hi : 0 < ‖grad v i‖ := norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)
  have hcos : ⟪grad v k, grad v i⟫ = -(Real.cos (dihedral v k i) * (‖grad v k‖ * ‖grad v i‖)) := by
    rw [cos_dihedral_grad hv, div_mul_cancel₀ _ (by positivity), neg_neg]
  rw [real_inner_comm (grad v k) (grad v i)]
  have hlt := (dihedral_mem_Ioo v hv k i hik.symm).2
  have h1 : n ≠ 1 := by
    rintro rfl
    rw [he, Nat.cast_one, div_one] at hlt
    exact lt_irrefl _ hlt
  have h2 : n ≠ 3 := by
    rintro rfl
    refine h3 ?_
    rw [hcos, he, Nat.cast_ofNat, Real.cos_pi_div_three]
    ring
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · have h5 : n = 2 := by omega
    subst h5
    left
    rw [hcos, he, Nat.cast_ofNat, Real.cos_pi_div_two]
    ring
  · right
    have h5 : dihedral v k i ≤ Real.pi / 4 := by
      rw [he]
      exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by exact_mod_cast h4)
    have h6 : Real.cos (Real.pi / 4) ≤ Real.cos (dihedral v k i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (dihedral_mem_Ioo v hv k i hik.symm).1.le (by linarith) h5
    rw [Real.cos_pi_div_four] at h6
    have h7 : 0 < √2 := by positivity
    have h8 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    set c := Real.cos (dihedral v k i) with hc
    have hc0 : 0 < c := by linarith
    refine ⟨by rw [hcos]; exact neg_neg_of_pos (by positivity), ?_⟩
    have h9 : 1 ≤ 2 * c ^ 2 := by nlinarith
    rw [hcos]
    have := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ (‖grad v k‖ * ‖grad v i‖) ^ 2)
    nlinarith

/-- Boundary rays with the image law do not exist up to twice the altitudes and the widths. -/
private theorem false_of_boundary (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (hy : PeriodicRay v L y) (hlaw : FollowsImageLaw v y) (hoff : OffEdges v y)
    (hact : ∀ i j, i ≠ j → Meets v y i j → ImageAngle (dihedral v i j))
    (h1 : ∀ i, ‖grad v i‖ ^ 2 ≤ 4 / L ^ 2)
    (h2 : ∀ i j, i ≠ j → ‖grad v i + grad v j‖ ^ 2 ≤ 4 / L ^ 2)
    (hbd : ∀ t, ∃ k, bary v k (y t) = 0) : False := by
  have hvert := not_vertex hv hL hy h1 h2 hbd
  obtain ⟨k, hk, hmeet⟩ := exists_face_of_boundary hL hy (visits hv hL hy) hbd
    fun a b c d f => not_opposite hv hL hy h2 hbd hvert f
  have hside : ∀ i, i ≠ k → ⟪grad v i, grad v k⟫ = 0 ∨ (⟪grad v i, grad v k⟫ < 0 ∧
      ‖grad v i‖ ^ 2 * ‖grad v k‖ ^ 2 ≤ 2 * ⟪grad v i, grad v k⟫ ^ 2) := by
    intro i hi
    refine inner_of_image_angle hv hi (hact k i hi.symm (hmeet i hi)) fun h3 => ?_
    obtain ⟨T, hT1, hT2⟩ := hmeet i hi
    refine not_third hv hy hlaw hoff hi hk (T := T) ?_ h3
    ext m
    rw [mem_contactFaces, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      by_contra hne
      push Not at hne
      exact not_three hv hvert hi.symm hne.1.symm hne.2.symm hT1 hT2 hm
    · rintro (rfl | rfl)
      exacts [hT1, hT2]
  obtain ⟨i, hik⟩ : ∃ i, i ≠ k := exists_ne k
  obtain ⟨j, l, f⟩ := exists_four hik.symm
  obtain ⟨t₁, -, a₁⟩ := hmeet i hik
  obtain ⟨t₂, -, a₂⟩ := hmeet j f.ac.symm
  obtain ⟨t₃, -, a₃⟩ := hmeet l f.ad.symm
  have hsum : grad v k + grad v i + grad v j + grad v l = 0 := by
    rw [← sum_four_eq f, grad_sum]
  have s₁ := hside i hik
  have s₂ := hside j f.ac.symm
  have s₃ := hside l f.ad.symm
  have hle {i : Face} (h : ⟪grad v i, grad v k⟫ = 0 ∨ (⟪grad v i, grad v k⟫ < 0 ∧
      ‖grad v i‖ ^ 2 * ‖grad v k‖ ^ 2 ≤ 2 * ⟪grad v i, grad v k⟫ ^ 2)) :
      ⟪grad v i, grad v k⟫ ≤ 0 := h.elim (fun h => h.le) fun h => h.1.le
  have hplane (r s : ℝ) : ⟪grad v k, y r - y s⟫ = 0 := by
    rw [← bary_sub, hk, hk, sub_zero]
  refine not_perimeter_le (X₁ := y t₁) (X₂ := y t₂) (X₃ := y t₃) hL hsum (FirstActive.grad_ne_zero hv k)
    (h1 i) (h1 j) (h1 l) (h2 k i f.ab) (h2 k j f.ac) (h2 k l f.ad) (hle s₁) (hle s₂) (hle s₃) ?_
    (hplane t₂ t₁) (hplane t₂ t₃) ?_ (perimeter_le_period hL hy t₁ t₂ t₃)
  · rcases s₁ with s₁ | s₁
    · rcases s₂ with s₂ | s₂
      · rcases s₃ with s₃ | s₃
        · exfalso
          have h := congrArg (fun w => ⟪w, grad v k⟫) hsum
          simp only [inner_add_left, inner_zero_left] at h
          rw [s₁, s₂, s₃, add_zero, add_zero, add_zero] at h
          exact FirstActive.grad_ne_zero hv k (inner_self_eq_zero.mp h)
        · exact Or.inr (Or.inr s₃.2)
      · exact Or.inr (Or.inl s₂.2)
    · exact Or.inl s₁.2
  · have h := bary_sum v (y t₂)
    rw [sum_four_eq f, hk, a₂] at h
    rw [← bary_sub, ← bary_sub, a₁, a₃]
    linarith

private theorem sq_le_of_le_inv {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (h : L ≤ 2 * a⁻¹) :
    a ^ 2 ≤ 4 / L ^ 2 := by
  have h1 : L * a ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h ha.le
    rwa [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hL ha]

/-- **Image rays visit the interior.** Every ray of a silent carrier that follows the image law is
in the interior at some time. -/
theorem exists_interior_of_silent (v : Fin 4 → Point) (L : ℝ) (K : Set Path)
    (hK : SilentCarrier v L K) (y : Path) (hyK : y ∈ K) (hlaw : FollowsImageLaw v y) :
    ∃ t, ∀ k, 0 < bary v k (y t) := by
  have hv := hK.independent
  have hL := hK.pos
  have hle := hK.le
  have hy : PeriodicRay v L y := carrier_subset hK.carrier hyK
  have hoff := silentRaysOffEdges v L K hK y hyK
  by_contra! hnot
  have hbd : ∀ t, ∃ k, bary v k (y t) = 0 := fun t => by
    obtain ⟨k, hk⟩ := hnot t
    exact ⟨k, le_antisymm hk (PeriodicRay.inside hy t k)⟩
  have hact : ∀ i j, i ≠ j → Meets v y i j → ¬ ActiveEdge v i j := by
    rintro i j - ⟨t, hi, hj⟩ h
    exact not_activeContact_of_not_carries hv hL hle hK.carrier hK.silent hyK
      (lipschitz_of_periodicRay hy) (exists_mem_faces_of_periodicRay hv hL hy) t
      ⟨i, j, h, mem_faces.mpr hi, mem_faces.mpr hj⟩
  have himage : ∀ i j, i ≠ j → Meets v y i j → ImageAngle (dihedral v i j) := fun i j hij hm => by
    by_contra h
    exact hact i j hij hm ⟨hij, h⟩
  have hnon : NonDiametral v → False := by
    intro hn
    have h0 : L ≤ 2 * min (minAltitude v) (width v) :=
      WithTop.coe_le_coe.mp (hle.trans (firstActive_le_two_mul_min_of_nonDiametral hv hn))
    refine false_of_boundary hv hL hy hlaw hoff himage (fun i => ?_) (fun i j hij => ?_) hbd
    · have h1 : minAltitude v ≤ altitude v i := Finset.inf'_le _ (Finset.mem_univ i)
      refine sq_le_of_le_inv (norm_pos_iff.mpr (FirstActive.grad_ne_zero hv i)) hL ?_
      change L ≤ 2 * altitude v i
      linarith [min_le_left (minAltitude v) (width v)]
    · have h1 := width_le_pair v i j hij
      refine sq_le_of_le_inv (inv_pos.mp (pairWidth_pos v hv i j hij)) hL ?_
      change L ≤ 2 * pairWidth v i j
      linarith [min_le_right (minAltitude v) (width v)]
  obtain ⟨l, hl, hh, hd⟩ := hK.shape
  match l, hl, hh, hd with
  | .interior k, _, hh, _ =>
    exact hnon (HearingTetrahedra.Wave.ForbiddenArc.strict_label_nonDiametral hv k hh)
  | .triangle true, _, hh, _ =>
    exact hnon (HearingTetrahedra.Wave.ForbiddenArc.triangle_label_nonDiametral hv hh)
  | .pair false, _, hh, hd =>
    exact false_of_right_openings hv hL hy hlaw hoff (visits hv hL hy) hbd fun i j hij hm =>
      right_of_meets_of_partition hv hh (hd rfl) hL hle hy hij (hact i j hij hm) hm

/-- **Transversality.** The rays of silent carriers that follow the image law are off all faces at a
dense set of times. -/
theorem imageRaysTransversal : ImageRaysTransversal :=
  imageRaysTransversal_of_exists_interior exists_interior_of_silent

end HearingTetrahedra.Wave.ImageEvaluation
