import HearingTetrahedra.Wave.ImageEvaluation.ChartExistence
import HearingTetrahedra.Wave.OrbitCover.AltitudeCensusMember
import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustCarrier
import HearingTetrahedra.Wave.RowEvaluation.VertexImageInvariant

/-!
# Balls of images along the altitude band with two ties

When both planar faces of the product chart are tied, their dihedral angle is `π / 3`, so the
vertex of the altitude is a product vertex with an image model. Every point of a member of the
band other than its two ends then has a ball of a finite group of images: the vertex with the
group of twelve elements, and the other points with the group of at most two faces.
-/

noncomputable section

open Set TopologicalSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.LocalModel HearingTetrahedra.Wave.ImageEvaluation
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

open ProductChart

variable {v : Fin 4 → Point} {L : ℝ} {A : MinimumAltitudeChart v}
  {G : ProductGeometry A.vertices}

/-- The cosine of a dihedral angle in terms of the normals of the chart. -/
private theorem cos_dihedral_chart (hv : AffineIndependent ℝ v) (a b : Fin 3) :
    Real.cos (dihedral v (A.perm a.succ) (A.perm b.succ)) =
      -⟪altitudeNormals A.vertices a, altitudeNormals A.vertices b⟫ /
        (‖altitudeNormals A.vertices a‖ * ‖altitudeNormals A.vertices b‖) := by
  have hc := A.scale_pos
  have h (m : Fin 3) : grad v (A.perm m.succ) = A.scale • altitudeNormals A.vertices m := by
    rw [altitudeNormals, chart_grad A hv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [cos_dihedral_grad hv, h a, h b, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, Real.norm_of_nonneg hc.le]
  field_simp

private theorem dihedral_eq_of_cos (hv : AffineIndependent ℝ v) {a b : Fin 4} (hab : a ≠ b)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (h : Real.cos (dihedral v a b) = Real.cos θ) :
    dihedral v a b = θ :=
  Real.injOn_cos (Ioo_subset_Icc_self (dihedral_mem_Ioo v hv a b hab)) hθ h

private theorem face_ne (A : MinimumAltitudeChart v) {a b : Fin 4} (h : a ≠ b) :
    A.perm a ≠ A.perm b := A.perm.injective.ne h

/-- The axial face of the chart is orthogonal to a face whose normal is orthogonal to the axis. -/
private theorem dihedral_axial (hv : AffineIndependent ℝ v) {m : Fin 3} (hm : G.i ≠ m)
    (horth : ⟪G.axis, altitudeNormals A.vertices m⟫ = 0) :
    dihedral v (A.perm G.i.succ) (A.perm m.succ) = Real.pi / 2 := by
  refine dihedral_eq_of_cos hv (face_ne A (fun h => hm (Fin.succ_injective _ h)))
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [cos_dihedral_chart hv, Real.cos_pi_div_two, G.axial_normal, real_inner_smul_left, horth,
    mul_zero, neg_zero, zero_div]

/-- **The cap angle.** With both ties the two planar faces of the chart meet at angle `π / 3`. -/
theorem dihedral_planar_of_ties (hv : AffineIndependent ℝ v)
    (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) :
    dihedral v (A.perm G.j.succ) (A.perm G.k.succ) = Real.pi / ((2 : ℕ) + 1) := by
  have hP : 0 < pairing G := neg_pos.mpr G.planar_inner_neg
  have h3 : Real.pi / ((2 : ℕ) + 1) = Real.pi / 3 := by norm_num
  rw [h3]
  refine dihedral_eq_of_cos hv (face_ne A (fun h => G.hjk (Fin.succ_injective _ h)))
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  have hn : ‖altitudeNormals A.vertices G.j‖ = ‖altitudeNormals A.vertices G.k‖ := by
    have h : sqJ G = sqK G := hj.trans hk.symm
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  have hsq : ‖altitudeNormals A.vertices G.j‖ * ‖altitudeNormals A.vertices G.k‖ =
      2 * pairing G := by
    rw [← hn, ← pow_two]
    exact hj
  have hin : -⟪altitudeNormals A.vertices G.j, altitudeNormals A.vertices G.k⟫ = pairing G := rfl
  rw [cos_dihedral_chart hv, Real.cos_pi_div_three, hsq, hin]
  field_simp

/-- **The vertex of the altitude has a ball of images** when both ties hold. Its contact faces are
the three faces of the chart other than the base, and its group has twelve elements. -/
theorem exists_altitude_vertex_groupBall (hv : AffineIndependent ℝ v)
    (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) :
    ∃ R > 0, ∃ e : Point ≃ᵃⁱ[ℝ] Point, GroupBall v (v (A.perm 0)) R
      {A.perm G.i.succ, A.perm G.j.succ, A.perm G.k.succ} (productImages 2) e := by
  have h0 (m : Fin 3) : A.perm m.succ ≠ A.perm 0 := face_ne A (Fin.succ_ne_zero m)
  have h1 {a b : Fin 3} (h : a ≠ b) : A.perm a.succ ≠ A.perm b.succ :=
    face_ne A fun e => h (Fin.succ_injective _ e)
  exact exists_vertex_groupBall hv (h0 G.i) (h0 G.j) (h0 G.k) (h1 G.hij) (h1 G.hik) (h1 G.hjk)
    one_le_two (dihedral_axial hv G.hij G.orthogonal_j) (dihedral_axial hv G.hik G.orthogonal_k)
    (dihedral_planar_of_ties hv hj hk)

/-- The vertex of the altitude has a chart when both ties hold. -/
theorem hasChart_altitude_vertex (hv : AffineIndependent ℝ v)
    (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) : HasChart v (v (A.perm 0)) := by
  have h0 (m : Fin 3) : A.perm m.succ ≠ A.perm 0 := face_ne A (Fin.succ_ne_zero m)
  have h1 {a b : Fin 3} (h : a ≠ b) : A.perm a.succ ≠ A.perm b.succ :=
    face_ne A fun e => h (Fin.succ_injective _ e)
  obtain ⟨-, e, h⟩ := exists_vertex_chartAt hv (h0 G.i) (h0 G.j) (h0 G.k) (h1 G.hij) (h1 G.hik)
    (h1 G.hjk) one_le_two (dihedral_axial hv G.hij G.orthogonal_j)
    (dihedral_axial hv G.hik G.orthogonal_k) (dihedral_planar_of_ties hv hj hk)
  exact ⟨_, _, e, h⟩

/-- With both ties the three faces of the chart at the vertex of the altitude meet pairwise at
angles of images. -/
theorem imageAngle_altitude_vertex (hv : AffineIndependent ℝ v)
    (hj : sqJ G = 2 * pairing G) (hk : sqK G = 2 * pairing G) {a b : Fin 4}
    (ha : a = A.perm G.i.succ ∨ a = A.perm G.j.succ ∨ a = A.perm G.k.succ)
    (hb : b = A.perm G.i.succ ∨ b = A.perm G.j.succ ∨ b = A.perm G.k.succ) (hab : a ≠ b) :
    ImageAngle (dihedral v a b) := by
  have right (m : Fin 3) (hm : G.i ≠ m)
      (horth : ⟪G.axis, altitudeNormals A.vertices m⟫ = 0) :
      ImageAngle (dihedral v (A.perm G.i.succ) (A.perm m.succ)) :=
    ⟨2, two_pos, by rw [dihedral_axial hv hm horth]; norm_num⟩
  have cap : ImageAngle (dihedral v (A.perm G.j.succ) (A.perm G.k.succ)) :=
    ⟨3, by norm_num, by rw [dihedral_planar_of_ties hv hj hk]; norm_num⟩
  have ij := right G.j G.hij G.orthogonal_j
  have ik := right G.k G.hik G.orthogonal_k
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ij
  · exact ik
  · rwa [dihedral_comm v]
  · exact absurd rfl hab
  · exact cap
  · rwa [dihedral_comm v]
  · rwa [dihedral_comm v]
  · exact absurd rfl hab

/-- A point on the three faces of the chart other than the base is the vertex of the altitude. -/
private theorem eq_vertex_of_three (hv : AffineIndependent ℝ v) {x : Point}
    (hi : bary v (A.perm G.i.succ) x = 0) (hj : bary v (A.perm G.j.succ) x = 0)
    (hk : bary v (A.perm G.k.succ) x = 0) : x = v (A.perm 0) := by
  have h (m : Fin 4) (hm : m ≠ A.perm 0) : bary v m x = 0 := by
    obtain ⟨a, rfl⟩ := A.perm.surjective m
    rcases face_cases G a with rfl | rfl | rfl | rfl
    exacts [absurd rfl hm, hi, hj, hk]
  refine eq_of_bary hv fun m => ?_
  rw [bary_vertex v hv]
  by_cases hm : m = A.perm 0
  · rw [hm, if_pos rfl, ← bary_sum v x]
    exact (Finset.sum_eq_single _ (fun b _ hb => h b hb) (by simp)).symm
  · rw [if_neg hm, h m hm]

/-- Contact faces inside one of the right edges of the axial face give no active contact. -/
private theorem contacts_right (hv : AffineIndependent ℝ v) {x : Point} {m : Fin 3}
    (hm : G.i ≠ m) (horth : ⟪G.axis, altitudeNormals A.vertices m⟫ = 0)
    (h : contactFaces v x ⊆ {A.perm G.i.succ, A.perm m.succ}) :
    (contactFaces v x).card ≤ 2 ∧ ¬ ActiveContact v x := by
  refine ⟨(Finset.card_le_card h).trans Finset.card_le_two, ?_⟩
  rintro ⟨a, b, hact, ha, hb⟩
  have hmem (c : Fin 4) (hc : c ∈ faces v x) : c = A.perm G.i.succ ∨ c = A.perm m.succ := by
    have h1 := h (show c ∈ contactFaces v x by simpa [contactFaces, mem_faces] using hc)
    simpa using h1
  have hθ := dihedral_axial (A := A) (G := G) hv hm horth
  have hπ : ImageAngle (dihedral v (A.perm G.i.succ) (A.perm m.succ)) :=
    ⟨2, two_pos, by rw [hθ]; norm_num⟩
  rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
  · exact hact.1 rfl
  · exact hact.2 hπ
  · exact hact.2 (by rwa [dihedral_comm v])
  · exact hact.1 rfl

/-- The points of a member of the band away from its ends are the vertex of the altitude, or lie
on at most two faces and on no active edge. -/
theorem contacts_of_member (hv : AffineIndependent ℝ v) {r : ℝ} (hr : r ∈ params G)
    (h1 : r ∈ Ioo (-1 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : Point}
    (hx : A.scale • x = path G r τ) :
    (r = 0 ∧ x = v (A.perm 0)) ∨ (contactFaces v x).card ≤ 2 ∧ ¬ ActiveContact v x := by
  have hbary (m : Fin 4) : bary v (A.perm m) x = bary A.vertices m (path G r τ) := by
    rw [← hx, chart_bary A hv]
  have hchart (c : Fin 4) (hc : c ∈ contactFaces v x) :
      ∃ a, A.perm a = c ∧ bary A.vertices a (path G r τ) = 0 := by
    obtain ⟨a, rfl⟩ := A.perm.surjective c
    exact ⟨a, rfl, (hbary a).symm.trans (by simpa [contactFaces] using hc)⟩
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hr hτ
  by_cases hτ1 : τ = 1
  swap
  · have hle : (contactFaces v x).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun c hc d hd => by_contra fun hcd => ?_
      obtain ⟨a, rfl, ha⟩ := hchart c hc
      obtain ⟨b, rfl, hb⟩ := hchart d hd
      rcases two_faces G hr hτ (fun h => hcd (by rw [h])) ha hb with h | ⟨-, h | h⟩
      · exact hτ1 h
      · exact h1.2.ne h
      · exact h1.1.ne' h
    refine Or.inr ⟨hle.trans one_le_two, ?_⟩
    rintro ⟨a, b, hact, ha, hb⟩
    exact hact.1 (Finset.card_le_one.mp hle a (by simpa [contactFaces, mem_faces] using ha) b
      (by simpa [contactFaces, mem_faces] using hb))
  have hsub (m : Fin 3)
      (h : ∀ a, bary A.vertices a (path G r τ) = 0 → a = G.i.succ ∨ a = m.succ) :
      contactFaces v x ⊆ {A.perm G.i.succ, A.perm m.succ} := by
    intro c hc
    obtain ⟨a, rfl, ha⟩ := hchart c hc
    rcases h a ha with rfl | rfl <;> simp
  have h0 (ha : bary A.vertices 0 (path G r τ) = 0) : False :=
    one_ne_zero (hτ1.symm.trans (z0.mp ha))
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · refine Or.inr (contacts_right hv G.hik G.orthogonal_k (hsub G.k fun a ha => ?_))
    rcases face_cases G a with rfl | rfl | rfl | rfl
    · exact (h0 ha).elim
    · exact Or.inl rfl
    · have h := zj.mp ha
      rw [min_eq_left hneg.le] at h
      linarith
    · exact Or.inr rfl
  · refine Or.inl ⟨hzero, eq_vertex_of_three (G := G) hv ?_ ?_ ?_⟩
    · exact (hbary _).trans (zi.mpr hτ1)
    · exact (hbary _).trans (zj.mpr (by rw [hτ1, hzero, min_self, add_zero]))
    · exact (hbary _).trans (zk.mpr (by rw [hτ1, hzero, max_self, sub_zero]))
  · refine Or.inr (contacts_right hv G.hij G.orthogonal_j (hsub G.j fun a ha => ?_))
    rcases face_cases G a with rfl | rfl | rfl | rfl
    · exact (h0 ha).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h := zk.mp ha
      rw [max_eq_left hpos.le] at h
      linarith

/-- **Balls along the altitude band.** Every point of every member other than the tied ends of the
band has a ball of images and a chart. The member through the vertex of the altitude is allowed
only when both ties hold. -/
theorem exists_altitude_band_groupBall (hv : AffineIndependent ℝ v) {r : ℝ} (hr : r ∈ params G)
    (h1 : r ∈ Ioo (-1 : ℝ) 1) (h0 : r = 0 → sqJ G = 2 * pairing G ∧ sqK G = 2 * pairing G)
    (hA : A.scale * L = 2) (t : ℝ) :
    (∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
      0 < R ∧ GroupBall v (altitudePath A G r t) R J I e) ∧
      HasChart v (altitudePath A G r t) := by
  have hmem : altitudePath A G r ∈ altitudeFamily A G := by
    refine ⟨0, r, hr, ContinuousMap.ext fun s => ?_⟩
    have hc := A.scale_pos.ne'
    rw [shiftPath_apply, add_zero, scalePath_apply, altitudePath_apply, smul_smul,
      mul_inv_cancel₀ hc, one_smul, mul_div_cancel₀ _ hc]
  have hin : Inside v (altitudePath A G r t) :=
    (altitudeFamily_subset_rays hv hA hmem).inside t
  have hx : A.scale • altitudePath A G r t = path G r (foldTime (A.scale * t)) := by
    rw [altitudePath_apply, smul_smul, mul_inv_cancel₀ A.scale_pos.ne', one_smul,
      path_fold]
  rcases contacts_of_member hv hr h1 (foldTime_mem _) hx with ⟨hr0, h⟩ | ⟨hcard, hact⟩
  · rw [h]
    obtain ⟨hj, hk⟩ := h0 hr0
    obtain ⟨R, hR, e, hball⟩ := exists_altitude_vertex_groupBall (A := A) (G := G) hv hj hk
    exact ⟨⟨R, _, _, e, hR, hball⟩, hasChart_altitude_vertex (G := G) hv hj hk⟩
  · refine ⟨exists_groupBall hv hin hcard hact, hasChart_of_not_active hv hact fun m hm => ?_⟩
    have h3 : contactFaces v (v m) = Finset.univ.erase m := by
      ext a
      simp only [contactFaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true, bary_vertex v hv]
      by_cases h : a = m <;> simp [h]
    rw [hm, h3, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
      Fintype.card_fin] at hcard
    omega

end HearingTetrahedra.Wave.RowEvaluation
