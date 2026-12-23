import HearingTetrahedra.Wave.LocalModel.WedgeImages
import HearingTetrahedra.Wave.LocalModel.ImageComparison
import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.FirstActive.TwoMirrorGeometry
import HearingTetrahedra.Wave.ImageEvaluation.CapMotions

/-! # Image charts of a tetrahedron at silent strata

Where the dihedral angles allow a reflection group, the tetrahedron coincides
with a chamber on the whole region cut out by the faces which do not pass
through the stratum: at a vertex with two right dihedral angles and third angle
`π / (n + 1)`, along an edge of dihedral angle `π / (n + 1)`, and at a face. -/

noncomputable section

open Set TopologicalSpace
open scoped RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ImageEvaluation

open PeriodicTrace LocalModel ForbiddenTrace

/-- A wedge of opening below `π` is the intersection of two half planes. -/
theorem mem_wedgeSet_iff {β : ℝ} (h0 : 0 < β) (hπ : β < Real.pi) (x : Point) :
    x ∈ wedgeSet β ↔ 0 < x 1 ∧ 0 < Real.sin β * x 0 - Real.cos β * x 1 := by
  change Complex.arg (planePart x) ∈ Ioo 0 β ↔ _
  set z := planePart x with hz
  have hre : z.re = x 0 := by simp [hz, planePart]
  have him : z.im = x 1 := by simp [hz, planePart]
  have hx : x 0 = ‖z‖ * Real.cos z.arg := by rw [Complex.norm_mul_cos_arg, hre]
  have hy : x 1 = ‖z‖ * Real.sin z.arg := by rw [Complex.norm_mul_sin_arg, him]
  have hs : Real.sin β * x 0 - Real.cos β * x 1 = ‖z‖ * Real.sin (β - z.arg) := by
    rw [hx, hy, Real.sin_sub]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, Complex.arg_zero] at h1
      exact lt_irrefl _ h1
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨?_, ?_⟩
    · rw [hy]
      exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans hπ))
    · rw [hs]
      exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) (by linarith))
  · rintro ⟨h1, h2⟩
    have hz0 : z ≠ 0 := by
      intro h
      rw [← him, h, Complex.zero_im] at h1
      exact lt_irrefl _ h1
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg : 0 < z.arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (him ▸ h1.le)) (fun h => ?_)
      have h3 := (Complex.arg_eq_zero_iff.mp h.symm).2
      rw [him] at h3
      exact h1.ne' h3
    refine ⟨harg, ?_⟩
    by_contra h
    have h3 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := β - z.arg)
      (by linarith [not_lt.mp h]) (by linarith [Complex.arg_le_pi z])
    rw [hs] at h2
    exact absurd h2 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hn.le h3))

/-- Coordinates about `p` whose basis extends a given orthonormal family. -/
private theorem exists_frame (p : Point) (f : Fin 3 → Point) (s : Set (Fin 3))
    (hf : Orthonormal ℝ (s.domRestrict f)) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point, e p = 0 ∧ ∀ x, ∀ i ∈ s, e x i = ⟪f i, x - p⟫ := by
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  refine ⟨(AffineIsometryEquiv.vaddConst ℝ p).symm.trans
    b.repr.toAffineIsometryEquiv, ?_, fun x i hi => ?_⟩
  · change b.repr (p - p) = 0
    rw [sub_self, map_zero]
  change b.repr (x - p) i = _
  rw [b.repr_apply_apply, hb i hi]

variable {v : Fin 4 → Point}

/-- The unit inward normal of the face opposite `i`. -/
private def unit (v : Fin 4 → Point) (i : Fin 4) : Point := ‖grad v i‖⁻¹ • grad v i

private theorem norm_unit (hv : AffineIndependent ℝ v) (i : Fin 4) : ‖unit v i‖ = 1 :=
  norm_smul_inv_norm (HearingTetrahedra.FirstActive.grad_ne_zero hv i)

private theorem inner_unit_pos (hv : AffineIndependent ℝ v) {m j : Fin 4} (h : m ≠ j)
    (x : Point) : 0 < ⟪unit v m, x - v j⟫ ↔ 0 < bary v m x := by
  have h1 := bary_sub v m x (v j)
  rw [bary_vertex v hv, if_neg h, sub_zero] at h1
  rw [unit, real_inner_smul_left, ← h1]
  exact mul_pos_iff_of_pos_left
    (inv_pos.mpr (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv m)))

private theorem inner_unit_zero (hv : AffineIndependent ℝ v) {m j : Fin 4} (h : m ≠ j)
    {x : Point} (hx : bary v m x = 0) : ⟪unit v m, x - v j⟫ = 0 := by
  have h1 := bary_sub v m x (v j)
  rw [bary_vertex v hv, if_neg h, sub_zero, hx] at h1
  rw [unit, real_inner_smul_left, ← h1, mul_zero]

/-- The dihedral angle in terms of the inward unit normals. -/
private theorem inner_unit (hv : AffineIndependent ℝ v) (k l : Fin 4) {β : ℝ}
    (h : TetraGram.dihedral v k l = β) : ⟪unit v k, unit v l⟫ = -Real.cos β := by
  have hc : (signedContent v)⁻¹ ≠ 0 := inv_ne_zero (signedContent_ne_zero v hv)
  have ha : InnerProductGeometry.angle (grad v k) (grad v l) = Real.pi - β := by
    rw [grad, grad, InnerProductGeometry.angle_smul_smul hc, ← h, TetraGram.dihedral]
    ring
  have h1 := InnerProductGeometry.cos_angle (grad v k) (grad v l)
  rw [ha, Real.cos_pi_sub] at h1
  rw [unit, unit, real_inner_smul_left, real_inner_smul_right, h1]
  field_simp

/-- Two faces at dihedral angle `β` form a wedge of opening `β`, in coordinates whose third
axis may be prescribed. -/
private theorem exists_wedge_frame (hv : AffineIndependent ℝ v) {j k l : Fin 4} (hk : k ≠ j)
    (hl : l ≠ j) {β : ℝ} (h0 : 0 < β) (hπ : β < Real.pi)
    (h : TetraGram.dihedral v k l = β) (c : Point) (s : Set (Fin 3))
    (hs : 2 ∈ s → ‖c‖ = 1 ∧ ⟪c, unit v k⟫ = 0 ∧ ⟪c, unit v l⟫ = 0) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point, e (v j) = 0 ∧ ∀ x,
      (e x ∈ wedgeSet β ↔ 0 < bary v k x ∧ 0 < bary v l x) ∧
      (2 ∈ s → e x 2 = ⟪c, x - v j⟫) ∧
      (bary v k x = 0 → bary v l x = 0 → e x 0 = 0 ∧ e x 1 = 0) ∧
      (e x 1 = ⟪unit v k, x - v j⟫ ∧
        Real.sin β * e x 0 - Real.cos β * e x 1 = ⟪unit v l, x - v j⟫) := by
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  set a := unit v k with ha
  set b := unit v l with hb
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, norm_unit hv, one_pow]
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, norm_unit hv, one_pow]
  have hab : ⟪a, b⟫ = -Real.cos β := inner_unit hv k l h
  have hba : ⟪b, a⟫ = -Real.cos β := by rw [real_inner_comm, hab]
  set d := (Real.sin β)⁻¹ • (b + Real.cos β • a) with hd
  have hda : ⟪d, a⟫ = 0 := by
    rw [hd, real_inner_smul_left, inner_add_left, real_inner_smul_left, hba, haa]
    ring
  have hdd : ⟪d, d⟫ = 1 := by
    have h2 : ⟪b + Real.cos β • a, b + Real.cos β • a⟫ = Real.sin β ^ 2 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        haa, hbb, hab, hba]
      linear_combination -(Real.sin_sq_add_cos_sq β)
    rw [hd, real_inner_smul_left, real_inner_smul_right, h2]
    field_simp
  have hunit (u : Point) (hu : ⟪u, u⟫ = 1) : ‖u‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hu, Real.sqrt_one]
  let f : Fin 3 → Point := ![d, a, c]
  let t : Set (Fin 3) := {i | i ≠ 2 ∨ 2 ∈ s}
  have hf : Orthonormal ℝ (t.domRestrict f) := by
    have hcd (h2 : 2 ∈ s) : ⟪c, d⟫ = 0 := by
      obtain ⟨_, h3, h4⟩ := hs h2
      rw [hd, real_inner_smul_right, inner_add_right, real_inner_smul_right, h3, h4]
      ring
    have h2t (h : (2 : Fin 3) ∈ t) : 2 ∈ s := h.resolve_left (fun h => h rfl)
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact hunit d hdd
      · exact hunit a haa
      · exact (hs (h2t hi)).1
    · rintro ⟨i, hi⟩ ⟨i', hi'⟩ hne
      have hne' : i ≠ i' := fun h => hne (Subtype.ext h)
      change ⟪f i, f i'⟫ = 0
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne'
      · exact hda
      · change ⟪d, c⟫ = 0
        rw [real_inner_comm]
        exact hcd (h2t hi')
      · change ⟪a, d⟫ = 0
        rw [real_inner_comm]
        exact hda
      · exact absurd rfl hne'
      · change ⟪a, c⟫ = 0
        rw [real_inner_comm]
        exact (hs (h2t hi')).2.1
      · exact hcd (h2t hi)
      · exact (hs (h2t hi)).2.1
      · exact absurd rfl hne'
  obtain ⟨e, hep, he⟩ := exists_frame (v j) f t hf
  have hmir (x : Point) : e x 1 = ⟪a, x - v j⟫ ∧
      Real.sin β * e x 0 - Real.cos β * e x 1 = ⟪b, x - v j⟫ := by
    have h0' : e x 0 = ⟪d, x - v j⟫ := he x 0 (Or.inl (by decide))
    have h1' : e x 1 = ⟪a, x - v j⟫ := he x 1 (Or.inl (by decide))
    refine ⟨h1', ?_⟩
    rw [h0', h1', hd, real_inner_smul_left, inner_add_left, real_inner_smul_left]
    field_simp
    ring
  refine ⟨e, hep, fun x => ⟨?_, fun h2 => he x 2 (Or.inr h2), fun hxk hxl => ?_, hmir x⟩⟩
  swap
  · have h0' : e x 0 = ⟪d, x - v j⟫ := he x 0 (Or.inl (by decide))
    have h1' : e x 1 = ⟪a, x - v j⟫ := he x 1 (Or.inl (by decide))
    have hza : ⟪a, x - v j⟫ = 0 := inner_unit_zero hv hk hxk
    have hzb : ⟪b, x - v j⟫ = 0 := inner_unit_zero hv hl hxl
    refine ⟨?_, h1'.trans hza⟩
    rw [h0', hd, real_inner_smul_left, inner_add_left, real_inner_smul_left, hza, hzb,
      mul_zero, add_zero, mul_zero]
  rw [mem_wedgeSet_iff h0 hπ, (hmir x).2, (hmir x).1, ha, hb, inner_unit_pos hv hk, inner_unit_pos hv hl]

private theorem imageOpening_lt_pi {n : ℕ} (hn : 1 ≤ n) : imageOpening n < Real.pi := by
  unfold imageOpening
  have h2 : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  exact div_lt_self Real.pi_pos h2

/-- A plane isometry which fixes the plane part fixes the point. -/
private theorem spaceAction_fix (r : ℂ ≃ₗᵢ[ℝ] ℂ) (y : Point) (h : r (planePart y) = planePart y) :
    spaceAction r y = y := by
  change (!₂[(r (planePart y)).re, (r (planePart y)).im, y 2] : Point) = y
  rw [h]
  ext i
  fin_cases i <;> simp [planePart]

private theorem four_faces : ∀ i j k l : Fin 4, i ≠ j → k ≠ j → l ≠ j → i ≠ k → i ≠ l →
    k ≠ l → ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l := by
  decide

/-- A vertex with two right dihedral angles and third angle `π / (n + 1)`: the silent
product cap. -/
theorem exists_cap_chart (hv : AffineIndependent ℝ v) {i j k l : Fin 4} (hij : i ≠ j)
    (hkj : k ≠ j) (hlj : l ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {n : ℕ} (hn : 1 ≤ n)
    (h1 : TetraGram.dihedral v i k = Real.pi / 2) (h2 : TetraGram.dihedral v i l = Real.pi / 2)
    (h3 : TetraGram.dihedral v k l = Real.pi / (n+1)) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point,
      (tetrahedronInterior v : Set Point) ∩ {x | 0 < bary v j x} =
        e ⁻¹' (imageEdgeProduct n : Set Point) ∩ {x | 0 < bary v j x} ∧
      (∀ g, (productImages n).action g (e (v j)) = e (v j)) ∧
      ∀ M : Point ≃ᵃⁱ[ℝ] Point, M ∈ contactGroup v {i, k, l} ↔
        ∃ g, RowEvaluation.imageMotion (productImages n) e g = M := by
  have hβ : TetraGram.dihedral v k l = imageOpening n := by
    rw [h3]
    unfold imageOpening
    push_cast
    rfl
  have h90 (m : Fin 4) (h : TetraGram.dihedral v i m = Real.pi / 2) :
      ⟪unit v i, unit v m⟫ = 0 := by
    rw [inner_unit hv i m h, Real.cos_pi_div_two, neg_zero]
  obtain ⟨e, hep, he⟩ := exists_wedge_frame hv hkj hlj (imageOpening_pos n)
    (imageOpening_lt_pi hn) hβ (unit v i) univ (fun _ => ⟨norm_unit hv i, h90 k h1, h90 l h2⟩)
  refine ⟨e, Set.ext fun x => and_congr_left fun hj => ?_, fun g => by rw [hep, map_zero],
    motions_cap hv hij hkj hlj hik hil hkl n e (fun x => (he x).2.1 (mem_univ _))
      (fun x => (he x).2.2.2.1) (fun x => (he x).2.2.2.2)⟩
  change x ∈ tetrahedronInterior v ↔ e x ∈ wedgeSet (imageOpening n) ∧ 0 < e x 2
  rw [mem_tetrahedronInterior_iff_bary hv, (he x).1, (he x).2.1 (mem_univ _),
    inner_unit_pos hv hij]
  have hall := four_faces i j k l hij hkj hlj hik hil hkl
  constructor
  · exact fun h => ⟨⟨h k, h l⟩, h i⟩
  · rintro ⟨⟨hk, hl⟩, hi⟩ m
    rcases hall m with rfl | rfl | rfl | rfl <;> assumption

/-- An edge of dihedral angle `π / (n + 1)`. -/
theorem exists_edge_chart (hv : AffineIndependent ℝ v) {i j k l : Fin 4} (hij : i ≠ j)
    (hkj : k ≠ j) (hlj : l ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {n : ℕ} (hn : 1 ≤ n)
    (h3 : TetraGram.dihedral v k l = Real.pi / (n+1)) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point,
      (tetrahedronInterior v : Set Point) ∩ {x | 0 < bary v i x ∧ 0 < bary v j x} =
        e ⁻¹' (imageWedge n : Set Point) ∩ {x | 0 < bary v i x ∧ 0 < bary v j x} ∧
      (∀ x, bary v k x = 0 → bary v l x = 0 →
        ∀ g, (WaveModel.image n).images.action g (e x) = e x) ∧
      ∀ M : Point ≃ᵃⁱ[ℝ] Point, M ∈ contactGroup v {k, l} ↔
        ∃ g, RowEvaluation.imageMotion (WaveModel.image n).images e g = M := by
  have hβ : TetraGram.dihedral v k l = imageOpening n := by
    rw [h3]
    unfold imageOpening
    push_cast
    rfl
  obtain ⟨e, _, he⟩ := exists_wedge_frame hv hkj hlj (imageOpening_pos n)
    (imageOpening_lt_pi hn) hβ 0 ∅ (fun h => h.elim)
  refine ⟨e, Set.ext fun x => and_congr_left fun hx => ?_, fun x hxk hxl g => ?_,
    motions_edge hv hkj hlj hkl n e (fun x => (he x).2.2.2.1) (fun x => (he x).2.2.2.2)⟩
  swap
  · obtain ⟨h0, h1⟩ := (he x).2.2.1 hxk hxl
    have hz : planePart (e x) = 0 := by simp [planePart, h0, h1]
    change spaceAction (DihedralPlane.action (n+1) g) (e x) = e x
    exact spaceAction_fix _ _ (by rw [hz, map_zero])
  change x ∈ tetrahedronInterior v ↔ e x ∈ wedgeSet (imageOpening n)
  rw [mem_tetrahedronInterior_iff_bary hv, (he x).1]
  have hall := four_faces i j k l hij hkj hlj hik hil hkl
  constructor
  · exact fun h => ⟨h k, h l⟩
  · rintro ⟨hk, hl⟩ m
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hx.1, hx.2, hk, hl]

/-- A single face: the half space, as the image model with one mirror. -/
theorem exists_face_chart (hv : AffineIndependent ℝ v) (k : Fin 4) :
    ∃ e : Point ≃ᵃⁱ[ℝ] Point,
      (tetrahedronInterior v : Set Point) ∩ {x | ∀ m ≠ k, 0 < bary v m x} =
        e ⁻¹' (imageWedge 0 : Set Point) ∩ {x | ∀ m ≠ k, 0 < bary v m x} ∧
      (∀ x, bary v k x = 0 → ∀ g, (WaveModel.image 0).images.action g (e x) = e x) ∧
      ∀ M : Point ≃ᵃⁱ[ℝ] Point, M ∈ contactGroup v {k} ↔
        ∃ g, RowEvaluation.imageMotion (WaveModel.image 0).images e g = M := by
  obtain ⟨j, hj⟩ := exists_ne k
  have hf : Orthonormal ℝ (({1} : Set (Fin 3)).domRestrict (fun _ => unit v k)) := by
    refine ⟨fun _ => norm_unit hv k, fun a b hab => ?_⟩
    exact absurd (Subsingleton.elim a b) hab
  obtain ⟨e, _, he⟩ := exists_frame (v j) (fun _ => unit v k) {1} hf
  refine ⟨e, Set.ext fun x => and_congr_left fun hx => ?_, fun x hxk g => ?_,
    motions_face hv hj.symm e (fun x => he x 1 rfl)⟩
  swap
  · have h1 : e x 1 = 0 := (he x 1 rfl).trans (inner_unit_zero hv hj.symm hxk)
    have hz : planePart (e x) = ((e x 0 : ℝ) : ℂ) := by simp [planePart, h1]
    change spaceAction (DihedralPlane.action (0+1) g) (e x) = e x
    refine spaceAction_fix _ _ ?_
    rw [hz]
    have hrot (i : ZMod 1) : DihedralPlane.rotation 1 i = 1 := by
      rw [Subsingleton.elim i 0, DihedralPlane.rotation, map_zero, Real.Angle.toCircle_zero,
        map_one]
    change DihedralPlane.isometry 1 g _ = _
    cases g with
    | r i =>
      change DihedralPlane.rotation 1 i _ = _
      rw [hrot]
      rfl
    | sr i =>
      change DihedralPlane.rotation 1 (-i) (Complex.conjLIE _) = _
      rw [hrot, Complex.conjLIE_apply, Complex.conj_ofReal]
      rfl
  change x ∈ tetrahedronInterior v ↔
    Complex.arg (planePart (e x)) ∈ Ioo 0 (Real.pi / ((0+1 : ℕ) : ℝ))
  have h1 : (planePart (e x)).im = e x 1 := by simp [planePart]
  have hw : Complex.arg (planePart (e x)) ∈ Ioo 0 (Real.pi / ((0+1 : ℕ) : ℝ)) ↔
      0 < e x 1 := by
    rw [zero_add, Nat.cast_one, div_one, ← h1]
    constructor
    · rintro ⟨ha, hb⟩
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mp ha.le) (fun h => ?_)
      rcases le_or_gt 0 (planePart (e x)).re with hr | hr
      · exact ha.ne' (Complex.arg_eq_zero_iff.mpr ⟨hr, h.symm⟩)
      · exact hb.ne (Complex.arg_eq_pi_iff.mpr ⟨hr, h.symm⟩)
    · intro h
      refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun h0 => ?_),
        lt_of_le_of_ne (Complex.arg_le_pi _) (fun hp => ?_)⟩
      · exact h.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
      · exact h.ne' (Complex.arg_eq_pi_iff.mp hp).2
  rw [mem_tetrahedronInterior_iff_bary hv, hw, he x 1 rfl, inner_unit_pos hv hj.symm]
  constructor
  · exact fun h => h k
  · intro h m
    by_cases hm : m = k
    · exact hm ▸ h
    · exact hx m hm

end HearingTetrahedra.Wave.ImageEvaluation
