import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRays

/-!
# The faces met by the members of the altitude family

A member of the altitude family of a normalized product chart meets each face of the chart at
one folded time. Hence a triangle on a member which covers all faces and touches an active edge
lies on the altitude or on a tied perpendicular, and its contact set is that segment.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover.ProductChart

variable {v : Face → Point} (G : ProductGeometry v)

/-- The members which are not in the open part of a band: the altitude and the
tied perpendiculars which occur in the chart. -/
def IsEnd (r : ℝ) : Prop :=
  r = 0 ∨ (r = 1 ∧ sqK G = 2 * pairing G) ∨ (r = -1 ∧ sqJ G = 2 * pairing G)

/-- An end parameter occurs in the chart. -/
theorem IsEnd.mem_params {r : ℝ} (h : IsEnd G r) : r ∈ params G := by
  rcases h with h | ⟨h, t⟩ | ⟨h, t⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨t, by rw [h]; exact ⟨zero_le_one, le_rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨t, by rw [h]; exact ⟨le_rfl, by norm_num⟩⟩)

private theorem zeros_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (tie : r = 0 ∨ sqK G = 2 * pairing G) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (bary v 0 (path G r τ) = 0 ↔ τ = 0) ∧ (bary v G.i.succ (path G r τ) = 0 ↔ τ = 1) ∧
      (bary v G.j.succ (path G r τ) = 0 ↔ τ = 1) ∧
        (bary v G.k.succ (path G r τ) = 0 ↔ τ = 1 - r) := by
  have hF := coneForm G
  have hX := hF.X_pos
  have gx := hF.guard_x
  have gy := hF.guard_y
  obtain ⟨ci, cl, cu⟩ := coordinates (G := G) hr tie hτ
  have fold := foldTime_eq hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : 0 < 1 - (sqK G - pairing G) := by linarith [sqK_lt_one G]
    rw [base_member G hr.1, fold]
    constructor
    · intro h
      have h1 : 0 ≤ min τ (1 - r) := le_min hτ.1 (by linarith [hr.2])
      have h2 := mul_nonneg hc.le (le_max_left 0 (τ - (1 - r)))
      have m0 : min τ (1 - r) = 0 := by linarith
      have m1 : (1 - (sqK G - pairing G)) * max 0 (τ - (1 - r)) = 0 := by linarith
      have m2 := (mul_eq_zero.mp m1).resolve_left hc.ne'
      have m3 : τ - (1 - r) ≤ 0 := m2 ▸ le_max_right 0 (τ - (1 - r))
      rwa [min_eq_left (by linarith)] at m0
    · intro h
      rw [h, min_eq_left (by linarith [hr.2]), max_eq_left (by linarith [hr.2])]
      ring
  · rw [ci, mul_eq_zero, or_iff_right (pow_ne_zero 2 G.scale_pos.ne'), sub_eq_zero, eq_comm]
  · rcases le_total τ (1 - r) with h | h
    · rw [(cl h).1]
      constructor
      · intro e
        have h1 : 0 ≤ (sqJ G - pairing G) * (1 - τ) :=
          mul_nonneg (by linarith) (by linarith [hτ.2])
        have h2 := mul_nonneg hr.1 hX.le
        have h3 : (sqJ G - pairing G) * (1 - τ) = 0 := by linarith
        have h4 := (mul_eq_zero.mp h3).resolve_left (by linarith)
        linarith
      · intro e
        have r0 : r = 0 := le_antisymm (by linarith) hr.1
        rw [e, r0]
        ring
    · rw [(cu h).1, mul_eq_zero, or_iff_right (by linarith : sqJ G ≠ 0), sub_eq_zero, eq_comm]
  · rcases le_total τ (1 - r) with h | h
    · rw [(cl h).2]
      rcases tie with r0 | t
      · rw [r0, zero_mul, sub_zero, sub_zero, mul_eq_zero,
          or_iff_right (by linarith : sqK G - pairing G ≠ 0), sub_eq_zero, eq_comm]
      · have e : (sqK G - pairing G) * (1 - τ) - r * pairing G = pairing G * (1 - r - τ) := by
          rw [t]
          ring
        rw [e, mul_eq_zero, or_iff_right hX.ne', sub_eq_zero, eq_comm]
    · rw [(cu h).2, mul_eq_zero, or_iff_right hX.ne', sub_eq_zero]

/-- The folded time at which a member meets each face of the chart. -/
theorem zeros {r : ℝ} (hr : r ∈ params G) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (bary v 0 (path G r τ) = 0 ↔ τ = 0) ∧ (bary v G.i.succ (path G r τ) = 0 ↔ τ = 1) ∧
      (bary v G.j.succ (path G r τ) = 0 ↔ τ = 1 + min r 0) ∧
        (bary v G.k.succ (path G r τ) = 0 ↔ τ = 1 - max r 0) := by
  have goal : ∀ a b : ℝ, a = 1 + min r 0 → b = 1 - max r 0 →
      (bary v 0 (path G r τ) = 0 ↔ τ = 0) → (bary v G.i.succ (path G r τ) = 0 ↔ τ = 1) →
      (bary v G.j.succ (path G r τ) = 0 ↔ τ = a) →
      (bary v G.k.succ (path G r τ) = 0 ↔ τ = b) →
      (bary v 0 (path G r τ) = 0 ↔ τ = 0) ∧ (bary v G.i.succ (path G r τ) = 0 ↔ τ = 1) ∧
        (bary v G.j.succ (path G r τ) = 0 ↔ τ = 1 + min r 0) ∧
          (bary v G.k.succ (path G r τ) = 0 ↔ τ = 1 - max r 0) := by
    rintro a b rfl rfl h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have pos (h : r ∈ Icc (0 : ℝ) 1) (tie : r = 0 ∨ sqK G = 2 * pairing G) := by
    have z := zeros_nonneg G h tie hτ
    exact goal 1 (1 - r) (by rw [min_eq_right h.1, add_zero]) (by rw [max_eq_left h.1])
      z.1 z.2.1 z.2.2.1 z.2.2.2
  have neg (h : -r ∈ Icc (0 : ℝ) 1) (tie : sqJ G = 2 * pairing G) := by
    have z := zeros_nonneg G.swapPlanar h (Or.inr (by rwa [pairing_swap])) hτ
    rw [path_swap, neg_neg] at z
    have r0 : r ≤ 0 := by linarith [h.1]
    exact goal (1 - -r) 1 (by rw [min_eq_left r0]; ring) (by rw [max_eq_right r0, sub_zero])
      z.1 z.2.1 z.2.2.2 z.2.2.1
  rcases hr with h | ⟨t, h⟩ | ⟨t, h⟩
  · exact pos (by rw [h]; exact ⟨le_rfl, zero_le_one⟩) (Or.inl h)
  · exact pos h (Or.inr t)
  · exact neg ⟨by linarith [h.2], by linarith [h.1]⟩ t

/-- The two ends of an end member are joined by a segment of unit length, and
every position lies on it. -/
theorem affine_end {r : ℝ} (hr : IsEnd G r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    path G r τ = (1 - τ) • path G r 0 + τ • path G r 1 := by
  have pos (H : ProductGeometry v) (s : ℝ) (h : s = 0 ∨ s = 1) :
      path H s τ = (1 - τ) • path H s 0 + τ • path H s 1 := by
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases h with rfl | rfl
    · rw [first_flight le_rfl hτ (by linarith [hτ.2]), first_flight le_rfl z (by norm_num),
        first_flight le_rfl o (by norm_num)]
      module
    · rw [second_flight zero_le_one hτ (by linarith [hτ.1]),
        second_flight zero_le_one z (by norm_num), second_flight zero_le_one o (by norm_num)]
      module
  rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact pos G r (Or.inl h)
  · exact pos G r (Or.inr h)
  · have s := pos G.swapPlanar 1 (Or.inr rfl)
    rwa [path_swap, ← h] at s

/-- The ends of an end member are at distance one. -/
theorem dist_end {r : ℝ} (hr : IsEnd G r) : dist (path G r 0) (path G r 1) = 1 := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have unit : ‖altitudeBaseNormal v‖ = 1 := by
    have h := inner_nn G
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have one (H : ProductGeometry v) (t : sqK H = 2 * pairing H) :
      dist (path H 1 0) (path H 1 1) = 1 := by
    have e : path H 1 0 - path H 1 1 = altitudeBaseNormal v - altitudeNormals v H.k := by
      rw [second_flight zero_le_one z (by norm_num), second_flight zero_le_one o (by norm_num)]
      module
    rw [dist_eq_norm, e, norm_second t]
  rcases hr with h | ⟨h, t⟩ | ⟨h, t⟩
  · have e : path G 0 0 - path G 0 1 = altitudeBaseNormal v := by
      rw [first_flight le_rfl z (by norm_num), first_flight le_rfl o (by norm_num)]
      module
    rw [h, dist_eq_norm, e, unit]
  · rw [h]
    exact one G t
  · have s := one G.swapPlanar (by rwa [pairing_swap])
    rw [path_swap] at s
    rw [h]
    exact s

/-- A point of a member as a point at its folded time. -/
theorem path_fold (r t : ℝ) : path G r t = path G r (foldTime t) := by
  rw [path_apply, path_apply, foldTime_eq (foldTime_mem t)]

/-- A point of a member which lies on two faces is at one of the two ends of the
segment, and the parameter is an end parameter, provided one pair of its faces is
not the pair of the axial face and another face. -/
theorem two_faces {r : ℝ} (hr : r ∈ params G) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {a b : Face}
    (hab : a ≠ b) (ha : bary v a (path G r τ) = 0) (hb : bary v b (path G r τ) = 0) :
    τ = 1 ∨ (τ = 0 ∧ (r = 1 ∨ r = -1)) := by
  obtain ⟨z0, zi, zj, zk⟩ := zeros G hr hτ
  have rb : r ∈ Icc (-1 : ℝ) 1 := by
    rcases hr with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact ⟨by norm_num, zero_le_one⟩
    · exact ⟨by linarith [h.1], h.2⟩
    · exact ⟨h.1, by linarith [h.2]⟩
  have at_time (m : Face) (hm : bary v m (path G r τ) = 0) :
      (m = 0 ∧ τ = 0) ∨ (m = G.i.succ ∧ τ = 1) ∨ (m = G.j.succ ∧ τ = 1 + min r 0) ∨
        (m = G.k.succ ∧ τ = 1 - max r 0) := by
    rcases face_cases G m with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, z0.mp hm⟩
    · exact Or.inr (Or.inl ⟨rfl, zi.mp hm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, zj.mp hm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, zk.mp hm⟩))
  by_cases h1 : τ = 1
  · exact Or.inl h1
  refine Or.inr ?_
  have key : (τ = 1 + min r 0 ∨ τ = 1 - max r 0) → τ = 0 → r = 1 ∨ r = -1 := by
    rintro (e | e) h0
    · rcases le_total r 0 with h | h
      · rw [min_eq_left h] at e
        exact Or.inr (by linarith)
      · rw [min_eq_right h] at e
        linarith
    · rcases le_total r 0 with h | h
      · rw [max_eq_right h] at e
        linarith
      · rw [max_eq_left h] at e
        exact Or.inl (by linarith)
  have both : τ = 1 + min r 0 → τ = 1 - max r 0 → False := by
    intro e1 e2
    have e3 : min r 0 + max r 0 = r := by rw [min_add_max, add_zero]
    have r0 : r = 0 := by linarith
    rw [r0, min_self, add_zero] at e1
    exact h1 e1
  rcases at_time a ha with ⟨ea, ta⟩ | ⟨-, ta⟩ | ⟨ea, ta⟩ | ⟨ea, ta⟩
  · rcases at_time b hb with ⟨eb, -⟩ | ⟨-, tb⟩ | ⟨-, tb⟩ | ⟨-, tb⟩
    · exact absurd (ea.trans eb.symm) hab
    · exact absurd tb h1
    · exact ⟨ta, key (Or.inl tb) ta⟩
    · exact ⟨ta, key (Or.inr tb) ta⟩
  · exact absurd ta h1
  · rcases at_time b hb with ⟨-, tb⟩ | ⟨-, tb⟩ | ⟨eb, -⟩ | ⟨-, tb⟩
    · exact ⟨tb, key (Or.inl ta) tb⟩
    · exact absurd tb h1
    · exact absurd (ea.trans eb.symm) hab
    · exact (both ta tb).elim
  · rcases at_time b hb with ⟨-, tb⟩ | ⟨-, tb⟩ | ⟨-, tb⟩ | ⟨eb, -⟩
    · exact ⟨tb, key (Or.inr ta) tb⟩
    · exact absurd tb h1
    · exact (both tb ta).elim
    · exact absurd (ea.trans eb.symm) hab

/-- A face of the axial index and a planar face meet at a right angle, which is
not active. -/
theorem not_active_axial {m : Fin 3} (hm : ⟪G.axis, altitudeNormals v m⟫ = 0) :
    ¬ ActiveEdge v G.i.succ m.succ := by
  intro h
  refine h.2 ⟨2, two_pos, ?_⟩
  have c : Real.cos (dihedral v G.i.succ m.succ) = 0 := by
    have o : ⟪grad v G.i.succ, grad v m.succ⟫ = 0 := by
      change ⟪altitudeNormals v G.i, altitudeNormals v m⟫ = 0
      rw [G.axial_normal, real_inner_smul_left, hm, mul_zero]
    rw [cos_dihedral_grad G.independent, o, neg_zero, zero_div]
  have r := dihedral_mem_Ioo v G.independent _ _ h.1
  have e := Real.injOn_cos (Set.Ioo_subset_Icc_self r)
    (show Real.pi / 2 ∈ Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (by rw [c, Real.cos_pi_div_two])
  rw [e]
  norm_num

/-- A feasible triangle on a member lies on an end member, the faces of its active
edge are the ones of that end, and its contact set is the whole segment. -/
theorem classify {r : ℝ} (hr : r ∈ params G) {x₁ x₂ x₃ : Point}
    (h₁ : ∃ t, path G r t = x₁) (h₂ : ∃ t, path G r t = x₂) (h₃ : ∃ t, path G r t = x₃)
    {a b : Face} (active : ActiveEdge v a b) (ha : bary v a x₁ = 0) (hb : bary v b x₁ = 0)
    (cover : ∀ m : Face, bary v m x₁ = 0 ∨ bary v m x₂ = 0 ∨ bary v m x₃ = 0) :
    IsEnd G r ∧ convexHull ℝ {x₁, x₂, x₃} = segment ℝ (path G r 0) (path G r 1) := by
  have fold : ∀ x : Point, (∃ t, path G r t = x) → ∃ τ ∈ Icc (0 : ℝ) 1, path G r τ = x := by
    rintro x ⟨t, rfl⟩
    exact ⟨foldTime t, foldTime_mem t, (path_fold G r t).symm⟩
  obtain ⟨τ₁, m₁, e₁⟩ := fold x₁ h₁
  obtain ⟨τ₂, m₂, e₂⟩ := fold x₂ h₂
  obtain ⟨τ₃, m₃, e₃⟩ := fold x₃ h₃
  have corner := two_faces G hr m₁ active.1 (e₁ ▸ ha) (e₁ ▸ hb)
  have ends : IsEnd G r := by
    rcases corner with h | ⟨-, h⟩
    · -- at the far end only the altitude carries an active edge
      by_cases r0 : r = 0
      · exact Or.inl r0
      rcases hr with h0 | ⟨t, hI⟩ | ⟨t, hI⟩
      · exact absurd h0 r0
      · have pos : 0 < r := lt_of_le_of_ne hI.1 (Ne.symm r0)
        have z := zeros G (Or.inr (Or.inl ⟨t, hI⟩)) m₁
        -- the faces at this time are the axial face and the first planar face
        have only : ∀ m : Face, bary v m x₁ = 0 → m = G.i.succ ∨ m = G.j.succ := by
          intro m hm
          rw [← e₁] at hm
          rcases face_cases G m with rfl | rfl | rfl | rfl
          · have := z.1.mp hm
            linarith
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have := z.2.2.2.mp hm
            rw [max_eq_left pos.le] at this
            linarith
        have no := not_active_axial G G.orthogonal_j
        rcases only a ha with ea | ea <;> rcases only b hb with eb | eb
        · exact absurd (ea.trans eb.symm) active.1
        · exact (no (ea ▸ eb ▸ active)).elim
        · have swp : ActiveEdge v b a :=
            ⟨active.1.symm, fun e => active.2 (by rwa [dihedral_comm v a b])⟩
          exact (no (eb ▸ ea ▸ swp)).elim
        · exact absurd (ea.trans eb.symm) active.1
      · have neg : r < 0 := lt_of_le_of_ne hI.2 r0
        have z := zeros G (Or.inr (Or.inr ⟨t, hI⟩)) m₁
        have only : ∀ m : Face, bary v m x₁ = 0 → m = G.i.succ ∨ m = G.k.succ := by
          intro m hm
          rw [← e₁] at hm
          rcases face_cases G m with rfl | rfl | rfl | rfl
          · have := z.1.mp hm
            linarith
          · exact Or.inl rfl
          · have := z.2.2.1.mp hm
            rw [min_eq_left neg.le] at this
            linarith
          · exact Or.inr rfl
        have no := not_active_axial G G.orthogonal_k
        rcases only a ha with ea | ea <;> rcases only b hb with eb | eb
        · exact absurd (ea.trans eb.symm) active.1
        · exact (no (ea ▸ eb ▸ active)).elim
        · have swp : ActiveEdge v b a :=
            ⟨active.1.symm, fun e => active.2 (by rwa [dihedral_comm v a b])⟩
          exact (no (eb ▸ ea ▸ swp)).elim
        · exact absurd (ea.trans eb.symm) active.1
    · rcases h with h | h
      · refine Or.inr (Or.inl ⟨h, ?_⟩)
        rcases hr with h0 | ⟨t, -⟩ | ⟨-, hI⟩
        · exact absurd (h.symm.trans h0) one_ne_zero
        · exact t
        · linarith [hI.2]
      · refine Or.inr (Or.inr ⟨h, ?_⟩)
        rcases hr with h0 | ⟨-, hI⟩ | ⟨t, -⟩
        · exact absurd (h.symm.trans h0) (by norm_num)
        · linarith [hI.1]
        · exact t
  refine ⟨ends, ?_⟩
  have onseg : ∀ τ ∈ Icc (0 : ℝ) 1, path G r τ ∈ segment ℝ (path G r 0) (path G r 1) := by
    intro τ hτ
    rw [affine_end G ends hτ]
    exact ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, sub_add_cancel _ _, rfl⟩
  -- both ends are corners
  have endpoint : ∀ (m : Face) (τ₀ : ℝ), (∀ τ ∈ Icc (0 : ℝ) 1,
      (bary v m (path G r τ) = 0 ↔ τ = τ₀)) → path G r τ₀ ∈ ({x₁, x₂, x₃} : Set Point) := by
    intro m τ₀ h
    rcases cover m with c | c | c
    · have := (h τ₁ m₁).mp (e₁ ▸ c)
      exact Or.inl (this ▸ e₁)
    · have := (h τ₂ m₂).mp (e₂ ▸ c)
      exact Or.inr (Or.inl (this ▸ e₂))
    · have := (h τ₃ m₃).mp (e₃ ▸ c)
      exact Or.inr (Or.inr (this ▸ e₃))
  have A := endpoint 0 0 fun τ hτ => (zeros G hr hτ).1
  have B := endpoint G.i.succ 1 fun τ hτ => (zeros G hr hτ).2.1
  refine (convexHull_min ?_ (convex_segment _ _)).antisymm ?_
  · rintro x (rfl | rfl | rfl)
    exacts [e₁ ▸ onseg τ₁ m₁, e₂ ▸ onseg τ₂ m₂, e₃ ▸ onseg τ₃ m₃]
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ A)
      (subset_convexHull ℝ _ B)

end HearingTetrahedra.Wave.OrbitCover.ProductChart
