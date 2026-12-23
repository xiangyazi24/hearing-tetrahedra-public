import HearingTetrahedra.Wave.OrbitCover.PlanarRowCoverChord
import HearingTetrahedra.Wave.FirstArrival.OrdinaryAngleGuards

/-!
# The planar contact triangle of a marked edge point

A least feasible triangle whose marked point satisfies the planar conditions is the triangle cut
out of the unfolded chord, and it carries the planar hinge certificate.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.CumulativeOrders
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {v : Face → Point}

/-- A least feasible triangle with marked point `X` on the edge `ab`, where `a` is
orthogonal to `c` and `d` and the other two corners close up to the unfolded
chord, is the planar contact triangle. -/
theorem planar_certificate_of_chord (hv : AffineIndependent ℝ v) (hs : WaveShape v)
    {a b c d : Face} (f : Four a b c d) {L : ℝ} (clock : firstActive v = (L : WithTop ℝ))
    (active : ActiveEdge v a b) {X q₁ q₂ : Point}
    (feas : FeasibleTriangle v (X, q₁, q₂))
    (least : ∀ u : Triple, FeasibleTriangle v u → trianglePerimeter (X, q₁, q₂) ≤
      trianglePerimeter u)
    (per : trianglePerimeter (X, q₁, q₂) = L)
    (xa : bary v a X = 0) (xb : bary v b X = 0)
    (h02 : ⟪grad v a, grad v c⟫ = 0) (h03 : ⟪grad v a, grad v d⟫ = 0)
    {A B k : ℝ} (hA : ‖grad v c‖ ^ 2 = A) (hB : ‖grad v d‖ ^ 2 = B)
    (hk : ⟪grad v c, grad v d⟫ = k) (hk0 : k ≠ 0) (hS : 0 < A + B + 2 * k)
    (xc : bary v c X = (A + k) / (A + B + 2 * k))
    (xd : bary v d X = (B + k) / (A + B + 2 * k))
    (chord : ‖faceMirror v d X - faceMirror v c X‖ = L) (hL : 0 < L) :
    ∃ Y Z : Point, PlanarHingeCertificate v a b c d X Y Z ∧
      contactSet (X, q₁, q₂) = contactSet (X, Y, Z) := by
  obtain ⟨inX, in₁, in₂, hact, hall⟩ := feas
  have hA0 : 0 < A := hA ▸ pow_pos
    (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv c)) 2
  have hB0 : 0 < B := hB ▸ pow_pos
    (norm_pos_iff.mpr (HearingTetrahedra.FirstActive.grad_ne_zero hv d)) 2
  -- the unfolded chord has positive determinant
  have eX' : faceMirror v c X = X - (2 * ((A + k) / (A + B + 2 * k)) / A) • grad v c := by
    rw [faceMirror, xc, hA]
  have eX'' : faceMirror v d X = X - (2 * ((B + k) / (A + B + 2 * k)) / B) • grad v d := by
    rw [faceMirror, xd, hB]
  have hdet : 0 < A * B - k ^ 2 := by
    have h := chord_norm_sq (X := X) hA hB hk hA0.ne' hB0.ne' hS.ne'
    rw [← eX', ← eX'', chord] at h
    have hp : 0 < 4 * (A * B - k ^ 2) / (A * B * (A + B + 2 * k)) := h ▸ pow_pos hL 2
    have := (div_pos_iff_of_pos_right (mul_pos (mul_pos hA0 hB0) hS)).mp hp
    linarith
  have hAk : 0 ≤ A + k := by
    have h := inX c
    rw [xc] at h
    simpa using (le_div_iff₀ hS).mp h
  have hBk : 0 ≤ B + k := by
    have h := inX d
    rw [xd] at h
    simpa using (le_div_iff₀ hS).mp h
  -- barycentric coordinates of the two images
  have cc : bary v c (faceMirror v c X) = -((A + k) / (A + B + 2 * k)) := by
    rw [bary_faceMirror_eq, real_inner_self_eq_norm_sq, xc, hA]
    field_simp
    ring
  have dc : bary v d (faceMirror v c X) =
      (B + k) / (A + B + 2 * k) - 2 * ((A + k) / (A + B + 2 * k)) / A * k := by
    rw [bary_faceMirror_eq, real_inner_comm (grad v c), xc, xd, hA, hk]
  have cd : bary v c (faceMirror v d X) =
      (A + k) / (A + B + 2 * k) - 2 * ((B + k) / (A + B + 2 * k)) / B * k := by
    rw [bary_faceMirror_eq, xc, xd, hB, hk]
  have dd : bary v d (faceMirror v d X) = -((B + k) / (A + B + 2 * k)) := by
    rw [bary_faceMirror_eq, real_inner_self_eq_norm_sq, xd, hB]
    field_simp
    ring
  have am : ∀ m : Face, ⟪grad v a, grad v m⟫ = 0 →
      bary v a (faceMirror v m X) = 0 := by
    intro m hm
    rw [bary_faceMirror_eq, hm, mul_zero, sub_zero, xa]
  -- the two points of the chord on the two faces
  set X' := faceMirror v c X with hX'
  set X'' := faceMirror v d X with hX''
  let P : ℝ → Point := fun τ => (1 - τ) • X' + τ • X''
  have baryP : ∀ (m : Face) (τ : ℝ),
      bary v m (P τ) = (1 - τ) * bary v m X' + τ * bary v m X'' := fun m τ =>
    bary_combination m X' X'' (sub_add_cancel 1 τ)
  have hD : A * B - k ^ 2 ≠ 0 := hdet.ne'
  have hS' : A + B + k * 2 ≠ 0 := by
    rw [mul_comm k 2]
    exact hS.ne'
  have hS'' : B + k * 2 + A ≠ 0 := fun h => hS' (by linear_combination h)
  let τc : ℝ := (A + k) * B / (2 * (A * B - k ^ 2))
  let τd : ℝ := 1 - (B + k) * A / (2 * (A * B - k ^ 2))
  have unique_c : ∀ τ, bary v c (P τ) = 0 → τ = τc := by
    intro τ h
    rw [baryP, cc, cd] at h
    dsimp only [τc]
    rw [eq_div_iff (mul_ne_zero two_ne_zero hD)]
    field_simp at h
    try field_simp [hS', hS''] at h
    linear_combination h
  have unique_d : ∀ τ, bary v d (P τ) = 0 → τ = τd := by
    intro τ h
    rw [baryP, dc, dd] at h
    dsimp only [τd]
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff (mul_ne_zero two_ne_zero hD)]
    field_simp at h
    try field_simp [hS', hS''] at h
    linear_combination -h
  have pab : ∀ τ, bary v a (P τ) = 0 := by
    intro τ
    rw [baryP, hX', hX'', am c h02, am d h03, mul_zero, mul_zero, add_zero]
  have span : dist X' X'' = L := by rw [dist_eq_norm, norm_sub_rev, chord]
  have onseg : ∀ W : Point, dist X' W + dist W X'' = dist X' X'' → ∃ τ, W = P τ := by
    intro W h
    have hw : W ∈ segment ℝ X' X'' := mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp h)
    rw [segment_eq_image] at hw
    obtain ⟨τ, _, hτ⟩ := hw
    exact ⟨τ, hτ.symm⟩
  -- the corners on `c` and `d` of a triangle of perimeter at most `L` lie on the chord
  have onchord : ∀ W T : Point, bary v c W = 0 → bary v d T = 0 →
      dist X W + dist W T + dist T X ≤ L → W = P τc ∧ T = P τd := by
    intro W T hW hT hle
    have hWm : dist X' W = dist X W := by
      conv_lhs => rw [hX', ← faceMirror_eq_self_of_mem_faces v c (mem_faces.mpr hW)]
      exact dist_faceMirror hv c X W
    have hTm : dist T X'' = dist T X := by
      conv_lhs => rw [hX'', ← faceMirror_eq_self_of_mem_faces v d (mem_faces.mpr hT)]
      exact dist_faceMirror hv d T X
    have t1 := dist_triangle X' W X''
    have t2 := dist_triangle W T X''
    have t3 := dist_triangle X' T X''
    have t4 := dist_triangle X' W T
    obtain ⟨τ, hτ⟩ := onseg W (by linarith)
    obtain ⟨σ, hσ⟩ := onseg T (by linarith)
    constructor
    · rw [hτ, unique_c τ (hτ ▸ hW)]
    · rw [hσ, unique_d σ (hσ ▸ hT)]
  -- the marked point is off `c` and `d`
  have short : ∀ σ : Equiv.Perm Face, ⟪grad v (σ 0), grad v (σ 1)⟫ = 0 →
      ⟪grad v (σ 2), grad v (σ 3)⟫ = 0 → 3 ≤ (faces v X).card → False := by
    intro σ s01 s23 hcard
    have hlt := below_altitude_of_two_right_pairs hv hs σ s01 s23 clock
    obtain ⟨i, hi⟩ := exists_vertex_of_three_incident_faces hv hcard
    exact feasibleTriangle_corner_ne_vertex_of_belowAltitude hv
      (t := (X, q₁, q₂)) ⟨inX, in₁, in₂, hact, hall⟩ (per.symm ▸ hlt) 0 i hi
  have balance : grad v a + grad v b + grad v c + grad v d = 0 := by
    have hb := (Equiv.sum_comp (HearingTetrahedra.Wave.FirstArrival.Four.permutation f)
      (grad v)).trans (grad_sum v)
    simp only [Fin.sum_univ_four] at hb
    exact hb
  have gb : grad v b = -(grad v a + grad v c + grad v d) := by
    rw [eq_neg_iff_add_eq_zero, ← balance]
    abel
  have three : ∀ m : Face, a ≠ m → b ≠ m → bary v m X = 0 → 3 ≤ (faces v X).card := by
    intro m ha hb hm
    have hsub : ({a, b, m} : Finset Face) ⊆ faces v X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_faces.mpr (by assumption)
    have hc3 : ({a, b, m} : Finset Face).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [f.ab, ha]), Finset.card_pair hb]
    exact hc3 ▸ Finset.card_le_card hsub
  have hAk' : A + k ≠ 0 := by
    intro h
    have right : ⟪grad v b, grad v c⟫ = 0 := by
      rw [gb, inner_neg_left, inner_add_left, inner_add_left, h02,
        real_inner_self_eq_norm_sq, hA, real_inner_comm (grad v c), hk, zero_add, h, neg_zero]
    refine short (HearingTetrahedra.Wave.FirstArrival.Four.permutation (show Four a d b c from
      ⟨f.ad, f.ab, f.ac, f.bd.symm, f.cd.symm, f.bc⟩)) h03 right
      (three c f.ac f.bc ?_)
    rw [xc, h, zero_div]
  have hBk' : B + k ≠ 0 := by
    intro h
    have right : ⟪grad v b, grad v d⟫ = 0 := by
      rw [gb, inner_neg_left, inner_add_left, inner_add_left, h03,
        real_inner_self_eq_norm_sq, hB, hk, zero_add, add_comm, h, neg_zero]
    refine short (HearingTetrahedra.Wave.FirstArrival.Four.permutation (show Four a c b d from
      ⟨f.ac, f.ab, f.ad, f.bc.symm, f.cd, f.bd⟩)) h02 right
      (three d f.ad f.bd ?_)
    rw [xd, h, zero_div]
  have hAkp : 0 < A + k := lt_of_le_of_ne hAk (Ne.symm hAk')
  have hBkp : 0 < B + k := lt_of_le_of_ne hBk (Ne.symm hBk')
  have Xc : 0 < bary v c X := xc ▸ div_pos hAkp hS
  have Xd : 0 < bary v d X := xd ▸ div_pos hBkp hS
  have distinct : τc ≠ τd := by
    intro h
    dsimp only [τc, τd] at h
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hD)] at h
    exact (mul_ne_zero hk0 hS.ne') (by linear_combination h)
  have no_both : ∀ W : Point, bary v c W = 0 → bary v d W = 0 →
      dist X W + dist W W + dist W X ≤ L → False := by
    intro W hc' hd' hle
    obtain ⟨h1, h2⟩ := onchord W W hc' hd' hle
    exact distinct (unique_d τc (h1 ▸ hd'))
  have cover : ∀ m : Face, 0 < bary v m X → bary v m q₁ = 0 ∨ bary v m q₂ = 0 := by
    intro m hm
    rcases hall m with h | h | h
    · exact absurd (mem_faces.mp h) hm.ne'
    · exact Or.inl (mem_faces.mp h)
    · exact Or.inr (mem_faces.mp h)
  have per' : dist X q₁ + dist q₁ q₂ + dist q₂ X = L := per
  have corners : ∃ Y Z : Point, Y = P τc ∧ Z = P τd ∧ bary v c Y = 0 ∧ bary v d Z = 0 ∧
      ((q₁ = Y ∧ q₂ = Z) ∨ (q₁ = Z ∧ q₂ = Y)) := by
    have flip : dist X q₂ + dist q₂ q₁ + dist q₁ X = L := by
      rw [← per', dist_comm X q₂, dist_comm q₂ q₁, dist_comm q₁ X]
      ring
    have one : bary v c q₁ = 0 → bary v d q₁ = 0 → False := fun h h' => by
      refine no_both q₁ h h' ?_
      rw [dist_self, add_zero, ← per', add_assoc, dist_comm q₁ X]
      linarith [dist_triangle q₁ q₂ X, dist_comm q₁ X]
    have two : bary v c q₂ = 0 → bary v d q₂ = 0 → False := fun h h' => by
      refine no_both q₂ h h' ?_
      rw [dist_self, add_zero, ← flip, dist_comm q₂ X]
      linarith [dist_triangle q₂ q₁ X, dist_comm q₂ X]
    rcases cover c Xc with hc' | hc' <;> rcases cover d Xd with hd' | hd'
    · exact (one hc' hd').elim
    · obtain ⟨h1, h2⟩ := onchord q₁ q₂ hc' hd' per'.le
      exact ⟨q₁, q₂, h1, h2, hc', hd', Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := onchord q₂ q₁ hc' hd' flip.le
      exact ⟨q₂, q₁, h1, h2, hc', hd', Or.inr ⟨rfl, rfl⟩⟩
    · exact (two hc' hd').elim
  obtain ⟨Y, Z, hY, hZ, Yc, Zd, hq⟩ := corners
  have inY : Inside v Y := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ in₁
    · exact h2 ▸ in₂
  have inZ : Inside v Z := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ▸ in₂
    · exact h1 ▸ in₁
  have Ya : bary v a Y = 0 := hY ▸ pab τc
  have Za : bary v a Z = 0 := hZ ▸ pab τd
  have Yd : bary v d Y = -k / A := by
    rw [hY, baryP, dc, dd]
    dsimp only [τc]
    field_simp
    rw [eq_comm, ← sub_eq_zero]
    field_simp
    ring
  have Zc : bary v c Z = -k / B := by
    rw [hZ, baryP, cc, cd]
    dsimp only [τd]
    field_simp
    rw [eq_comm, ← sub_eq_zero]
    field_simp
    ring
  have hkneg : 0 < -k := by
    have h := inY d
    rw [Yd] at h
    have h' : 0 ≤ -k := by simpa using (le_div_iff₀ hA0).mp h
    exact lt_of_le_of_ne h' (Ne.symm (neg_ne_zero.mpr hk0))
  have Ydp : 0 < bary v d Y := Yd ▸ div_pos hkneg hA0
  have Zcp : 0 < bary v c Z := Zc ▸ div_pos hkneg hB0
  have total : ∀ W : Point, bary v a W + bary v b W + bary v c W + bary v d W = 1 := by
    intro W
    have h := (Equiv.sum_comp (HearingTetrahedra.Wave.FirstArrival.Four.permutation f)
      (fun i => bary v i W)).trans (bary_sum v W)
    simp only [Fin.sum_univ_four] at h
    exact h
  have Yb : 0 < bary v b Y := by
    have h := total Y
    rw [Ya, Yc, Yd] at h
    have e : bary v b Y = (A + k) / A := by
      rw [add_div, div_self hA0.ne']
      rw [neg_div] at h
      linarith
    exact e ▸ div_pos hAkp hA0
  have Zb : 0 < bary v b Z := by
    have h := total Z
    rw [Za, Zd, Zc] at h
    have e : bary v b Z = (B + k) / B := by
      rw [add_div, div_self hB0.ne']
      rw [neg_div] at h
      linarith
    exact e ▸ div_pos hBkp hB0
  have faces_eq : ∀ (W : Point) (m n r t : Face), (∀ x : Face, x = m ∨ x = n ∨ x = r ∨ x = t) →
      bary v m W = 0 → bary v n W = 0 → 0 < bary v r W → 0 < bary v t W →
      faces v W = {m, n} := by
    intro W m n r t cases4 hm hn hr ht
    ext x
    rw [mem_faces, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases cases4 x with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hx) hr.ne'
      · exact absurd (h ▸ hx) ht.ne'
    · rintro (rfl | rfl) <;> assumption
  have FX : faces v X = {a, b} :=
    faces_eq X a b c d (four_label_cases f) xa xb Xc Xd
  have FY : faces v Y = {a, c} := faces_eq Y a c b d (fun x => by
    rcases four_label_cases f x with h | h | h | h <;> simp [h]) Ya Yc Yb Ydp
  have FZ : faces v Z = {a, d} := faces_eq Z a d b c (fun x => by
    rcases four_label_cases f x with h | h | h | h <;> simp [h]) Za Zd Zb Zcp
  have card2 : ∀ x y : Face, ({x, y} : Finset Face).card ≤ 2 := fun x y => Finset.card_le_two
  have perYZ : trianglePerimeter (X, Y, Z) = L := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact per
    · rw [← h1, ← h2, ← per]
      simp only [trianglePerimeter]
      rw [dist_comm X q₂, dist_comm q₂ q₁, dist_comm q₁ X]
      ring
  have feasYZ : FeasibleTriangle v (X, Y, Z) :=
    feasible_of_faces f X Y Z active inX inY inZ (mem_faces.mpr xa) (mem_faces.mpr xb)
      (mem_faces.mpr Yc) (mem_faces.mpr Zd)
  have minimal : CycleMinimizer v (X, Y, Z) := by
    refine ⟨feasibleTriangle_cycleFeasible feasYZ, fun u hu => ?_⟩
    obtain ⟨hin, hcov, i, hi⟩ := hu
    obtain ⟨u₁, u₂, u₃⟩ := u
    have i0 : Inside v u₁ := hin 0
    have i1 : Inside v u₂ := hin 1
    have i2 : Inside v u₃ := hin 2
    have cov : ∀ m, m ∈ faces v u₁ ∨ m ∈ faces v u₂ ∨ m ∈ faces v u₃ := by
      intro m
      obtain ⟨j, hj⟩ := hcov m
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
    rw [perYZ, ← per]
    fin_cases i
    · exact least (u₁, u₂, u₃) ⟨i0, i1, i2, hi, cov⟩
    · have h := least (u₂, u₃, u₁) ⟨i1, i2, i0, hi, fun m => by
        rcases cov m with h | h | h
        exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]⟩
      refine h.trans (le_of_eq ?_)
      simp only [trianglePerimeter]
      ring
    · have h := least (u₃, u₁, u₂) ⟨i2, i0, i1, hi, fun m => by
        rcases cov m with h | h | h
        exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]⟩
      refine h.trans (le_of_eq ?_)
      simp only [trianglePerimeter]
      ring
  have XY : X ≠ Y := fun h => Xc.ne' (h.symm ▸ Yc)
  have XZ : X ≠ Z := fun h => Xd.ne' (h.symm ▸ Zd)
  have YZ : Y ≠ Z := fun h => Ydp.ne' (h.symm ▸ Zd)
  have nondeg : Nondegenerate (X, Y, Z) := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact XY | exact XY.symm | exact XZ | exact XZ.symm | exact YZ | exact YZ.symm
    · have nX : dist Y Z < dist Y X + dist X Z := dist_lt_of_face xb Yb Zb
      have nY : dist X Z < dist X Y + dist Y Z := dist_lt_of_face Yc Xc Zcp
      have nZ : dist X Y < dist X Z + dist Z Y := dist_lt_of_face Zd Xd Ydp
      intro i j l hij hjl hil
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl hij
        | exact absurd rfl hjl
        | exact absurd rfl hil
        | (simp [corner, dist_comm] at nX nY nZ ⊢; linarith)
  have cfg : PlanarHingeConfig v a b c d X Y Z :=
    { hv := hv
      four := f
      active := active
      xa := mem_faces.mpr xa
      xb := mem_faces.mpr xb
      ya := mem_faces.mpr Ya
      yc := mem_faces.mpr Yc
      minimal := minimal
      nondegenerate := nondeg
      noVertex := fun i => by
        fin_cases i
        · exact FX ▸ card2 a b
        · exact FY ▸ card2 a c
        · exact FZ ▸ card2 a d }
  refine ⟨Y, Z, cfg.planar_hinge_certificate, ?_⟩
  unfold contactSet
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · simp only [h1, h2, Set.pair_comm Z Y]

end HearingTetrahedra.Wave.OrbitCover
