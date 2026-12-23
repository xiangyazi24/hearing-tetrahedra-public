import HearingTetrahedra.FirstActive.Collinear
import HearingTetrahedra.WedgeBounds.Dihedral
import HearingTetrahedra.WedgeBounds.FaceSection
import Mathlib.Tactic.Module

/-!
# Realization of the acute normal section

An acute end of a common perpendicular between opposite open edges is split.  The inward wall
directions at the split foot, the subangles with the departing segment, and the balancing wall
speeds are constructed from the tetrahedron: the normal section at the split edge is cut by the
opposite open foot, and its two boundary rays are the projected edge directions.  The sines of
the two subangles provide positive speeds satisfying `r sin φ = s sin ψ`.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open scoped RealInnerProductSpace Topology
open Filter InnerProductGeometry NormedSpace

/-- A nonnegative coordinate that does not vanish is positive. -/
private theorem section_bary_pos_of_not_mem_faces {v : Face → Point} {P : Point} {i : Face}
    (hP : Inside v P) (hi : i ∉ faces v P) : 0 < bary v i P :=
  lt_of_le_of_ne (hP i) (fun hzero => hi (mem_faces.mpr hzero.symm))

/-- The complement of the first pair in a four-label scheme is the second pair. -/
private theorem section_compl_pair_eq {a b c d : Face} (f : Four a b c d) :
    ({a, b} : Finset Face)ᶜ = {c, d} := by
  ext i
  rcases four_label_cases f i with rfl | rfl | rfl | rfl
  · simp [f.ac, f.ad]
  · simp [f.bc, f.bd]
  · simp [Ne.symm f.ac, Ne.symm f.bc]
  · simp [Ne.symm f.ad, Ne.symm f.bd]

/-- The inner product with a normalized vector is the quotient by its norm. -/
private theorem section_inner_normalize_eq (u z : Point) :
    ⟪u, normalize z⟫ = ⟪u, z⟫ / ‖z‖ := by
  rw [NormedSpace.normalize, real_inner_smul_right, div_eq_mul_inv, mul_comm]

/-! ## Realization of the acute normal section -/

/-- A sum over the four distinct labels in their given order. -/
private theorem sum_four_eq {a b c d : Face} (f : Four a b c d)
    {M : Type*} [AddCommGroup M] (g : Face → M) :
    ∑ i : Face, g i = g a + g b + g c + g d := by
  rcases f with ⟨hab, hac, had, hbc, hbd, hcd⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [Fin.sum_univ_four] <;> abel

/-- A point in the common locus of two faces is a combination of the other two vertices. -/
private theorem point_eq_other_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {P : Point}
    (ha : a ∈ faces v P) (hb : b ∈ faces v P) :
    P = bary v c P • v c + bary v d P • v d := by
  have hrec := bary_reconstruct hv P
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v P)] at hrec
  rw [sum_four_eq f (fun i => bary v i P • v i), mem_faces.mp ha, mem_faces.mp hb] at hrec
  simp only [zero_smul, add_zero, zero_add] at hrec
  exact hrec.symm

/-- A point in the common locus of the complementary pair is a combination of the first pair. -/
private theorem point_eq_active_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {P : Point}
    (hc : c ∈ faces v P) (hd : d ∈ faces v P) :
    P = bary v a P • v a + bary v b P • v b := by
  have hrec := bary_reconstruct hv P
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum v P)] at hrec
  rw [sum_four_eq f (fun i => bary v i P • v i), mem_faces.mp hc, mem_faces.mp hd] at hrec
  simp only [zero_smul, add_zero] at hrec
  exact hrec.symm

/-- On the line of the active pair the two complementary coordinates sum to one. -/
private theorem bary_pair_sum_left {v : Face → Point} {a b c d : Face} (f : Four a b c d)
    {P : Point} (hc : c ∈ faces v P) (hd : d ∈ faces v P) :
    bary v a P + bary v b P = 1 := by
  have hs := bary_sum v P
  rw [sum_four_eq f (fun i => bary v i P), mem_faces.mp hc, mem_faces.mp hd] at hs
  linarith

/-- On the line of the split pair the two active coordinates sum to one. -/
private theorem bary_pair_sum_right {v : Face → Point} {a b c d : Face} (f : Four a b c d)
    {P : Point} (ha : a ∈ faces v P) (hb : b ∈ faces v P) :
    bary v c P + bary v d P = 1 := by
  have hs := bary_sum v P
  rw [sum_four_eq f (fun i => bary v i P), mem_faces.mp ha, mem_faces.mp hb] at hs
  linarith

/-- Two distinct face labels containing a point with exactly two incident faces
determine those two faces. -/
private theorem faces_eq_pair_of_mem {v : Face → Point} {a b : Face} {X : Point}
    (hab : a ≠ b) (hcard : (faces v X).card = 2)
    (ha : a ∈ faces v X) (hb : b ∈ faces v X) :
    faces v X = {a, b} := by
  have hsub : ({a, b} : Finset Face) ⊆ faces v X := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  have hpair : ({a, b} : Finset Face).card = 2 := by
    rw [Finset.card_pair hab]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hpair])).symm

/-- Every configuration with an active first foot, a common perpendicular to
the opposite edge, and an acute opposite dihedral angle produces the geometric
data of an acute-end split. -/
theorem acuteEndSplit_exists {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} (f : Four a b c d) {X Y : Point}
    (active : ActiveEdge v a b) (feet : OppositeFeet v X Y)
    (xa : a ∈ faces v X) (xb : b ∈ faces v X)
    (hacute : 0 < Real.cos (dihedral v c d)) :
    ∃ (p q : Point) (φ ψ r s : ℝ),
      AcuteEndSplit v a b c d X Y p q (dihedral v c d) φ ψ r s := by
  have hfaceX : faces v X = {a, b} :=
    faces_eq_pair_of_mem active.1 feet.pair xa xb
  have hfaceY : faces v Y = {c, d} := by
    rw [feet.opposite, hfaceX, section_compl_pair_eq f]
  have hYc : c ∈ faces v Y := by rw [hfaceY]; simp
  have hYd : d ∈ faces v Y := by rw [hfaceY]; simp
  have hYa : 0 < bary v a Y := by
    apply section_bary_pos_of_not_mem_faces feet.inside_right
    rw [hfaceY]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f.ac, f.ad⟩
  have hYb : 0 < bary v b Y := by
    apply section_bary_pos_of_not_mem_faces feet.inside_right
    rw [hfaceY]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f.bc, f.bd⟩
  have hcX : c ∉ faces v X := by
    rw [hfaceX]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h : c = a => f.ac h.symm, fun h : c = b => f.bc h.symm⟩
  have hdX : d ∉ faces v X := by
    rw [hfaceX]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h : d = a => f.ad h.symm, fun h : d = b => f.bd h.symm⟩
  have hXcpos : 0 < bary v c X := section_bary_pos_of_not_mem_faces feet.inside_left hcX
  have hXdpos : 0 < bary v d X := section_bary_pos_of_not_mem_faces feet.inside_left hdX
  have hXsum : bary v c X + bary v d X = 1 := bary_pair_sum_right f xa xb
  have hXdecomp : X = bary v c X • v c + bary v d X • v d :=
    point_eq_other_pair hv f xa xb
  have hXcd : X ∈ openSegment ℝ (v c) (v d) :=
    ⟨bary v c X, bary v d X, hXcpos, hXdpos, hXsum, hXdecomp.symm⟩
  have hYsum : bary v a Y + bary v b Y = 1 := bary_pair_sum_left f hYc hYd
  have hYdecomp : Y = bary v a Y • v a + bary v b Y • v b :=
    point_eq_active_pair hv f hYc hYd
  have hYva : Y - v a = bary v b Y • (v b - v a) := by
    calc
      Y - v a = (bary v a Y • v a + bary v b Y • v b) - v a := by
        conv_lhs => rw [hYdecomp]
      _ = bary v b Y • (v b - v a) := by
        have hba : bary v a Y = 1 - bary v b Y := by linarith [hYsum]
        rw [hba, sub_smul, one_smul, smul_sub]
        module
  have hcb : c ≠ b := fun h => f.bc h.symm
  have hca : c ≠ a := fun h => f.ac h.symm
  have hdb : d ≠ b := fun h => f.bd h.symm
  have hda : d ≠ a := fun h => f.ad h.symm
  have hgc_ab : ⟪grad v c, v b - v a⟫ = 0 := by
    have h := bary_sub v c (v b) (v a)
    rw [bary_vertex v hv, bary_vertex v hv, if_neg hcb, if_neg hca, sub_self] at h
    exact h.symm
  have hgd_ab : ⟪grad v d, v b - v a⟫ = 0 := by
    have h := bary_sub v d (v b) (v a)
    rw [bary_vertex v hv, bary_vertex v hv, if_neg hdb, if_neg hda, sub_self] at h
    exact h.symm
  have hperpYX : ⟪v b - v a, Y - X⟫ = 0 := by
    apply feet.normal_right (u := v b - v a)
    intro i hi
    rw [hfaceY] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hgc_ab
    · exact hgd_ab
  have hperpXY : ⟪v b - v a, X - Y⟫ = 0 := by
    rw [show X - Y = -(Y - X) by abel, inner_neg_right, hperpYX, neg_zero]
  have hXneY : X ≠ Y := by
    intro hXY
    have hdist := feet.distance
    rw [hXY, dist_self] at hdist
    have hw := width_pos v hv
    linarith
  have hu_ne : v b - v a ≠ 0 := by
    intro hu0
    have hba : v b = v a := sub_eq_zero.mp hu0
    exact f.ab (hv.injective hba).symm
  have hinneru : ⟪v b - v a, X - v a⟫ = bary v b Y * ‖v b - v a‖ ^ 2 := by
    have hdecomp : X - v a = (X - Y) + (Y - v a) := by abel
    rw [hdecomp, inner_add_right, hperpXY, zero_add, hYva, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hsecXY : sectionPoint (v a) (v b) X = X - Y := by
    unfold sectionPoint
    rw [transverse_apply, axial, hinneru]
    have hnorm : ‖v b - v a‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
    have hcoef : bary v b Y * ‖v b - v a‖ ^ 2 / ‖v b - v a‖ ^ 2 = bary v b Y := by
      field_simp [hnorm]
    rw [hcoef, ← hYva]
    abel
  have hreg : RegularSection (v a) (v b) (v c) (v d) := by
    simpa only [RegularSection, sectionPoint] using
      section_regular v hv a b c d f.ac f.ad f.bc f.bd f.cd
  let p0 : Point := sectionPoint (v a) (v b) (v d)
  let q0 : Point := sectionPoint (v a) (v b) (v c)
  let z : Point := sectionPoint (v a) (v b) X
  have hz_eq : z = X - Y := hsecXY
  have hz_ne : z ≠ 0 := by
    rw [hz_eq]
    exact sub_ne_zero.mpr hXneY
  have hp0_ne : p0 ≠ 0 := by
    have h := hreg.2 0
    simpa only [p0, zero_smul] using h
  have hq0_ne : q0 ≠ 0 := by
    simpa only [q0] using hreg.1
  have hsplit := hreg.split_angle hXcd
  dsimp only at hsplit
  let p : Point := normalize p0
  let q : Point := normalize q0
  let φ : ℝ := angle p z
  let ψ : ℝ := angle q z
  have hφeq : φ = angle z p0 := by
    dsimp only [φ, p]
    rw [angle_normalize_left, angle_comm]
  have hψeq : ψ = angle q0 z := by
    dsimp only [ψ, q]
    rw [angle_normalize_left]
  have hφpos : 0 < φ := by
    rw [hφeq]
    exact hsplit.2.1
  have hψpos : 0 < ψ := by
    rw [hψeq]
    exact hsplit.1
  have hopen_eq : edgeOpening (v a) (v b) (v c) (v d) = dihedral v c d :=
    edgeOpening_eq_dihedral v hv a b c d f.ab f.ac f.ad f.bc f.bd f.cd
  have hsum : φ + ψ = dihedral v c d := by
    rw [hφeq, hψeq, ← hopen_eq]
    linarith [hsplit.2.2]
  have hp_norm : ‖p‖ = 1 := by
    dsimp only [p]
    exact NormedSpace.norm_normalize hp0_ne
  have hq_norm : ‖q‖ = 1 := by
    dsimp only [q]
    exact NormedSpace.norm_normalize hq0_ne
  have hangle_pq : angle p q = dihedral v c d := by
    dsimp only [p, q]
    rw [angle_normalize_left, angle_normalize_right, angle_comm, ← hopen_eq]
    rfl
  have hwall_angle : ⟪p, q⟫ = Real.cos (dihedral v c d) := by
    have hcos : Real.cos (angle p q) = ⟪p, q⟫ / (‖p‖ * ‖q‖) := by
      rw [InnerProductGeometry.cos_angle]
    rw [hangle_pq, hp_norm, hq_norm] at hcos
    simpa using hcos.symm
  have hgc_vd_zero : ⟪grad v c, v d - v a⟫ = 0 := by
    have h := bary_sub v c (v d) (v a)
    rw [bary_vertex v hv, bary_vertex v hv, if_neg f.cd, if_neg hca, sub_self] at h
    exact h.symm
  have hgd_vd_one : ⟪grad v d, v d - v a⟫ = 1 := by
    have h := bary_sub v d (v d) (v a)
    rw [bary_vertex v hv d d, bary_vertex v hv d a, if_pos rfl, if_neg hda, sub_zero] at h
    exact h.symm
  have hgd_va_zero : ⟪grad v d, v c - v a⟫ = 0 := by
    have h := bary_sub v d (v c) (v a)
    rw [bary_vertex v hv, bary_vertex v hv,
      if_neg (fun hdc : d = c => f.cd hdc.symm), if_neg hda, sub_self] at h
    exact h.symm
  have hgc_vc_one : ⟪grad v c, v c - v a⟫ = 1 := by
    have h := bary_sub v c (v c) (v a)
    rw [bary_vertex v hv c c, bary_vertex v hv c a, if_pos rfl, if_neg hca, sub_zero] at h
    exact h.symm
  have hgc_p0 : ⟪grad v c, p0⟫ = 0 := by
    dsimp only [p0, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hgc_vd_zero, hgc_ab]
    ring
  have hgd_p0 : ⟪grad v d, p0⟫ = 1 := by
    dsimp only [p0, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hgd_vd_one, hgd_ab]
    ring
  have hgd_q0 : ⟪grad v d, q0⟫ = 0 := by
    dsimp only [q0, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hgd_va_zero, hgd_ab]
    ring
  have hgc_q0 : ⟪grad v c, q0⟫ = 1 := by
    dsimp only [q0, sectionPoint]
    rw [transverse_apply, inner_sub_right, real_inner_smul_right, hgc_vc_one, hgc_ab]
    ring
  have hp_wall_c : ⟪grad v c, p⟫ = 0 := by
    dsimp only [p]
    rw [section_inner_normalize_eq, hgc_p0, zero_div]
  have hp_inward_d : 0 < ⟪grad v d, p⟫ := by
    dsimp only [p]
    rw [section_inner_normalize_eq, hgd_p0]
    exact div_pos one_pos (norm_pos_iff.mpr hp0_ne)
  have hq_wall_d : ⟪grad v d, q⟫ = 0 := by
    dsimp only [q]
    rw [section_inner_normalize_eq, hgd_q0, zero_div]
  have hq_inward_c : 0 < ⟪grad v c, q⟫ := by
    dsimp only [q]
    rw [section_inner_normalize_eq, hgc_q0]
    exact div_pos one_pos (norm_pos_iff.mpr hq0_ne)
  have hcosφ : Real.cos φ = ⟪p, z⟫ / ‖z‖ := by
    dsimp only [φ]
    rw [InnerProductGeometry.cos_angle, hp_norm, one_mul]
  have hp_proj : ⟪p, Y - X⟫ / ‖Y - X‖ = -Real.cos φ := by
    rw [hcosφ, show Y - X = -z by rw [hz_eq]; abel, inner_neg_right, norm_neg, neg_div]
  have hcosψ : Real.cos ψ = ⟪q, z⟫ / ‖z‖ := by
    dsimp only [ψ]
    rw [InnerProductGeometry.cos_angle, hq_norm, one_mul]
  have hq_proj : ⟪q, Y - X⟫ / ‖Y - X‖ = -Real.cos ψ := by
    rw [hcosψ, show Y - X = -z by rw [hz_eq]; abel, inner_neg_right, norm_neg, neg_div]
  have hγmem : dihedral v c d ∈ Set.Ioo 0 Real.pi := dihedral_mem_Ioo v hv c d f.cd
  have hγlt : dihedral v c d < Real.pi / 2 := by
    rw [← Real.arccos_cos hγmem.1.le hγmem.2.le]
    exact Real.arccos_lt_pi_div_two.mpr hacute
  have hφlt : φ < Real.pi / 2 := by linarith [hsum, hψpos, hγlt]
  have hψlt : ψ < Real.pi / 2 := by linarith [hsum, hφpos, hγlt]
  have hr_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_mem_Ioo ⟨hψpos, by linarith [hψlt, Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_mem_Ioo ⟨hφpos, by linarith [hφlt, Real.pi_pos]⟩
  have hbalance : Real.sin ψ * Real.sin φ = Real.sin φ * Real.sin ψ :=
    mul_comm _ _
  refine ⟨p, q, φ, ψ, Real.sin ψ, Real.sin φ, ?_⟩
  exact
    { four := f
      active := active
      feet := feet
      xa := xa
      xb := xb
      yc := hYc
      yd := hYd
      opening := rfl
      acute := hacute
      phi_pos := hφpos
      psi_pos := hψpos
      angle_sum := hsum
      hp := hp_norm
      hq := hq_norm
      wall_angle := hwall_angle
      p_wall_c := hp_wall_c
      p_inward_d := hp_inward_d
      q_wall_d := hq_wall_d
      q_inward_c := hq_inward_c
      p_proj := hp_proj
      q_proj := hq_proj
      r_pos := hr_pos
      s_pos := hs_pos
      balance := hbalance }

end HearingTetrahedra.FirstActive
