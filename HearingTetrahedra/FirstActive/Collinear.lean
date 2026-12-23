import HearingTetrahedra.FirstActive.Homothety
import HearingTetrahedra.WedgeBounds.Dihedral
import HearingTetrahedra.WedgeBounds.FaceSection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module

/-!
# Collinear minimizing cycles and the acute-end split

This module treats the collinear minima of the first active length.  A collinear admissible
triangle with perimeter at most twice the width is a common perpendicular of opposite open
edges, and an active mark lies at one of its ends.  At an acute end whose opposite end carries
an active mark, splitting the acute end into two points on its two incident walls shortens the
cycle: in the normal section the excess of the two axial projections over the middle leg is
`4rs·cos γ`.  The split keeps the active end fixed and requires the acute opening; a right-angle
opening, or a split that drops the active mark, is not excluded here.
-/

noncomputable section

namespace HearingTetrahedra.FirstActive

open FourFacePaths TetraGram WedgeBounds
open scoped RealInnerProductSpace Topology
open Filter InnerProductGeometry NormedSpace

/-! ## Collinear minima -/

/-- Three corners are collinear with one corner between the other two. -/
def CollinearTriple (t : Triple) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    corner t j ∈ segment ℝ (corner t i) (corner t k)

/-- A point of a segment divides its length into two parts. -/
private theorem collinear_seg_dist {x y z : Point} (hz : z ∈ segment ℝ x y) :
    dist x z + dist z y = dist x y := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  have hz_eq : z = a • x + b • y := hcomb.symm
  have hxz : x - z = b • (x - y) := by
    rw [hz_eq]
    calc
      x - (a • x + b • y) = (1 - a) • x - b • y := by module
      _ = b • x - b • y := by rw [show 1 - a = b by linarith]
      _ = b • (x - y) := by rw [smul_sub]
  have hzy : z - y = a • (x - y) := by
    rw [hz_eq]
    calc
      a • x + b • y - y = a • x + (b - 1) • y := by module
      _ = a • x + (-a) • y := by rw [show b - 1 = -a by linarith]
      _ = a • (x - y) := by rw [smul_sub]; module
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hxz, hzy, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg ha]
  rw [← add_mul, add_comm b a, hab, one_mul]

/-- A face met at a point of a segment inside the solid is met at an endpoint. -/
private theorem collinear_face_or {v : Face → Point} {i : Face} {x y z : Point}
    (hx : Inside v x) (hy : Inside v y) (hz : z ∈ segment ℝ x y)
    (hi : i ∈ faces v z) : i ∈ faces v x ∨ i ∈ faces v y := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  have hz_eq : z = a • x + b • y := hcomb.symm
  have hzero : a * bary v i x + b * bary v i y = 0 := by
    have h := mem_faces.mp hi
    rw [hz_eq, bary_affine_comb v i hab x y] at h
    exact h
  have htx : a * bary v i x = 0 := by
    have h1 : 0 ≤ a * bary v i x := mul_nonneg ha (hx i)
    have h2 : 0 ≤ b * bary v i y := mul_nonneg hb (hy i)
    linarith
  have hty : b * bary v i y = 0 := by
    have h1 : 0 ≤ a * bary v i x := mul_nonneg ha (hx i)
    have h2 : 0 ≤ b * bary v i y := mul_nonneg hb (hy i)
    linarith
  rcases mul_eq_zero.mp htx with ha0 | hxzero
  · have hb1 : b = 1 := by linarith
    have hyzero : bary v i y = 0 := by
      rw [hb1, one_mul] at hty
      exact hty
    exact Or.inr (mem_faces.mpr hyzero)
  · exact Or.inl (mem_faces.mpr hxzero)

/-- A point of a closed segment different from both endpoints lies in the open segment. -/
private theorem collinear_open_segment {x y z : Point} (hz : z ∈ segment ℝ x y)
    (hx : z ≠ x) (hy : z ≠ y) : z ∈ openSegment ℝ x y := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hz
  have hapos : 0 < a := by
    apply lt_of_le_of_ne ha
    intro h0
    have hb1 : b = 1 := by linarith [hab, h0]
    have hzy : z = y := by
      rw [← hcomb, h0.symm, hb1]
      simp
    exact hy hzy
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb
    intro h0
    have ha1 : a = 1 := by linarith [hab, h0]
    have hzx : z = x := by
      rw [← hcomb, h0.symm, ha1]
      simp
    exact hx hzx
  exact ⟨a, b, hapos, hbpos, hab, hcomb⟩

/-- The three indices of `Fin 3` are exhausted by three pairwise distinct ones. -/
private theorem fin3_three_cases {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
  intro m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all

/-- Two distinct indices of `Fin 3` leave a third distinct index. -/
private theorem fin3_third {i k : Fin 3} (hik : i ≠ k) :
    ∃ l : Fin 3, l ≠ i ∧ l ≠ k := by
  fin_cases i <;> fin_cases k <;> simp_all <;>
    first
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩

/-- A collinear triple has perimeter twice the distance of its extreme corners. -/
private theorem collinear_perimeter_eq {t : Triple} {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hseg : corner t j ∈ segment ℝ (corner t i) (corner t k)) :
    trianglePerimeter t = 2 * dist (corner t i) (corner t k) := by
  have hperm := trianglePerimeter_perm t hij hik hjk
  have hsum := collinear_seg_dist (x := corner t i) (y := corner t k)
    (z := corner t j) hseg
  rw [hperm]
  linarith

/-- A collinear admissible cycle of length at most twice the width is the
common perpendicular of opposite open edges, of length exactly twice the
width, and its active mark lies at an end. -/
theorem collinear_endpoints_oppositeFeet {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hs : Sector v) {t : Triple}
    (hfeas : CycleFeasible v t) (hcol : CollinearTriple t)
    (hle : trianglePerimeter t ≤ 2 * width v) :
    ∃ i k : Fin 3, i ≠ k ∧ OppositeFeet v (corner t i) (corner t k) ∧
      trianglePerimeter t = 2 * width v ∧
      (∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k)) ∧
      (ActiveContact v (corner t i) ∨ ActiveContact v (corner t k)) := by
  rcases hcol with ⟨i, j, k, hij, hjk, hik, hseg⟩
  have hmem : ∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k) := by
    intro m
    rcases fin3_three_cases hij hjk hik m with rfl | rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact hseg
    · exact right_mem_segment ℝ _ _
  have hper : trianglePerimeter t = 2 * dist (corner t i) (corner t k) :=
    collinear_perimeter_eq hij hjk hik hseg
  have hvisit : Visits v (corner t i) [] (corner t k) := by
    intro face
    obtain ⟨r, hr⟩ := hfeas.2.1 face
    rcases collinear_face_or (hfeas.1 i) (hfeas.1 k) (hmem r) hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hge : width v ≤ dist (corner t i) (corner t k) := by
    have h := fourFacePath hv hs hvisit
    simpa [chainLen] using h
  have hdist : dist (corner t i) (corner t k) = width v := by
    have hle' : 2 * dist (corner t i) (corner t k) ≤ 2 * width v := by
      rwa [hper] at hle
    linarith
  have heq : chainLen (corner t i) [] (corner t k) = width v := by
    simpa [chainLen] using hdist
  obtain ⟨hopp, _, hopen⟩ := fourFacePath_rigid hv hs hvisit heq
  obtain ⟨r, hr⟩ := hfeas.2.2
  have hrmem : corner t r = corner t i ∨ corner t r = corner t k := by
    by_cases hix : corner t r = corner t i
    · exact Or.inl hix
    · by_cases hky : corner t r = corner t k
      · exact Or.inr hky
      · exfalso
        have hzopen : corner t r ∈
            openSegment ℝ (corner t i) (corner t k) :=
          collinear_open_segment (hmem r) hix hky
        obtain ⟨f1, _, _, hf1, _⟩ := hr
        have hpos := hopen (corner t r) hzopen f1
        have hzero : bary v f1 (corner t r) = 0 := mem_faces.mp hf1
        linarith
  refine ⟨i, k, hik, hopp, ?_, hmem, ?_⟩
  · rw [hper, hdist]
  · rcases hrmem with h | h
    · exact Or.inl (by rw [← h]; exact hr)
    · exact Or.inr (by rw [← h]; exact hr)

/-- The same characterization for a marked admissible triangle. -/
theorem feasible_collinear_endpoints_oppositeFeet {v : Face → Point}
    (hv : AffineIndependent ℝ v) (hs : Sector v) {t : Triple}
    (hfeas : FeasibleTriangle v t) (hcol : CollinearTriple t)
    (hle : trianglePerimeter t ≤ 2 * width v) :
    ∃ i k : Fin 3, i ≠ k ∧ OppositeFeet v (corner t i) (corner t k) ∧
      trianglePerimeter t = 2 * width v ∧
      (∀ m : Fin 3, corner t m ∈ segment ℝ (corner t i) (corner t k)) ∧
      (ActiveContact v (corner t i) ∨ ActiveContact v (corner t k)) :=
  collinear_endpoints_oppositeFeet hv hs (feasibleTriangle_cycleFeasible hfeas) hcol hle

/-! ## The acute-end split -/

/-- Geometric data for splitting an acute end `Y` of a common perpendicular
`XY` while keeping the active end `X` fixed.  The unit vectors `p` and `q`
are the inward wall directions at `Y` in the two faces `c` and `d` meeting
at `Y`; `γ` is their opening, `φ` and `ψ` are the subangles of the departing
segment, and `r`, `s` are positive wall speeds balancing their sines. -/
structure AcuteEndSplit (v : Face → Point) (a b c d : Face) (X Y p q : Point)
    (γ φ ψ r s : ℝ) : Prop where
  /-- The four face labels are distinct. -/
  four : Four a b c d
  /-- The edge at the fixed end is active. -/
  active : ActiveEdge v a b
  /-- The fixed end is one foot of an opposite-edge common perpendicular. -/
  feet : OppositeFeet v X Y
  /-- The active edge at `X` is the intersection of faces `a` and `b`. -/
  xa : a ∈ faces v X
  /-- The active edge at `X` is the intersection of faces `a` and `b`. -/
  xb : b ∈ faces v X
  /-- The split edge at `Y` is the intersection of faces `c` and `d`. -/
  yc : c ∈ faces v Y
  /-- The split edge at `Y` is the intersection of faces `c` and `d`. -/
  yd : d ∈ faces v Y
  /-- The opening at the split edge is the interior dihedral angle. -/
  opening : γ = dihedral v c d
  /-- The split edge is acute. -/
  acute : 0 < Real.cos γ
  /-- The first subangle is positive. -/
  phi_pos : 0 < φ
  /-- The second subangle is positive. -/
  psi_pos : 0 < ψ
  /-- The subangles exhaust the opening. -/
  angle_sum : φ + ψ = γ
  /-- The first wall direction is a unit vector. -/
  hp : ‖p‖ = 1
  /-- The second wall direction is a unit vector. -/
  hq : ‖q‖ = 1
  /-- The angle between the two inward wall directions is the opening. -/
  wall_angle : ⟪p, q⟫ = Real.cos γ
  /-- The first wall direction lies in face `c`. -/
  p_wall_c : ⟪grad v c, p⟫ = 0
  /-- The first wall direction points inward across face `d`. -/
  p_inward_d : 0 < ⟪grad v d, p⟫
  /-- The second wall direction lies in face `d`. -/
  q_wall_d : ⟪grad v d, q⟫ = 0
  /-- The second wall direction points inward across face `c`. -/
  q_inward_c : 0 < ⟪grad v c, q⟫
  /-- The first wall makes angle `φ` with the departing segment. -/
  p_proj : ⟪p, Y - X⟫ / ‖Y - X‖ = -Real.cos φ
  /-- The second wall makes angle `ψ` with the departing segment. -/
  q_proj : ⟪q, Y - X⟫ / ‖Y - X‖ = -Real.cos ψ
  /-- The first wall speed is positive. -/
  r_pos : 0 < r
  /-- The second wall speed is positive. -/
  s_pos : 0 < s
  /-- The wall speeds balance the sine components of the subangles. -/
  balance : r * Real.sin φ = s * Real.sin ψ

/-- The active faces at the fixed end of an acute split are exactly its two faces. -/
private theorem acuteEnd_faces_X {v : Face → Point} {a b c d : Face} {X Y p q : Point}
    {γ φ ψ r s : ℝ} (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    faces v X = {a, b} := by
  have hsub : ({a, b} : Finset Face) ⊆ faces v X := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h.xa
    · exact h.xb
  have hcard : ({a, b} : Finset Face).card = 2 := by
    rw [Finset.card_pair h.active.1]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h.feet.pair, hcard])).symm

/-- The complement of the first pair in a four-label scheme is the second pair. -/
private theorem compl_pair_eq {a b c d : Face} (f : Four a b c d) :
    ({a, b} : Finset Face)ᶜ = {c, d} := by
  ext i
  rcases four_label_cases f i with rfl | rfl | rfl | rfl
  · simp [f.ac, f.ad]
  · simp [f.bc, f.bd]
  · simp [Ne.symm f.ac, Ne.symm f.bc]
  · simp [Ne.symm f.ad, Ne.symm f.bd]

/-- The split faces at an acute end are exactly the two faces opposite the active pair. -/
private theorem acuteEnd_faces_Y {v : Face → Point} {a b c d : Face} {X Y p q : Point}
    {γ φ ψ r s : ℝ} (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    faces v Y = {c, d} := by
  rw [h.feet.opposite, acuteEnd_faces_X h, compl_pair_eq h.four]

/-- A nonnegative coordinate that does not vanish is positive. -/
private theorem bary_pos_of_not_mem_faces {v : Face → Point} {P : Point} {i : Face}
    (hP : Inside v P) (hi : i ∉ faces v P) : 0 < bary v i P :=
  lt_of_le_of_ne (hP i) (fun hzero => hi (mem_faces.mpr hzero.symm))

/-- The barycentric coordinates of the active pair are positive at the split foot. -/
private theorem acuteEnd_bary_Y_a {v : Face → Point} {a b c d : Face} {X Y p q : Point}
    {γ φ ψ r s : ℝ} (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    0 < bary v a Y := by
  apply bary_pos_of_not_mem_faces h.feet.inside_right
  rw [acuteEnd_faces_Y h]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h.four.ac, h.four.ad⟩

/-- The second barycentric coordinate of the active pair is positive at the split foot. -/
private theorem acuteEnd_bary_Y_b {v : Face → Point} {a b c d : Face} {X Y p q : Point}
    {γ φ ψ r s : ℝ} (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    0 < bary v b Y := by
  apply bary_pos_of_not_mem_faces h.feet.inside_right
  rw [acuteEnd_faces_Y h]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h.four.bc, h.four.bd⟩

/-- A barycentric coordinate varies linearly under a linear displacement. -/
private theorem bary_add_smul_linear (v : Face → Point) (i : Face) (x u : Point) (ε : ℝ) :
    bary v i (x + ε • u) = bary v i x + ε * ⟪grad v i, u⟫ := by
  have h := bary_sub v i (x + ε • u) x
  rw [add_sub_cancel_left, real_inner_smul_right] at h
  linarith

/-- A positive barycentric coordinate stays positive for small displacements. -/
private theorem eventually_bary_pos_split {v : Face → Point} {i : Face} {x u : Point}
    (hx : 0 < bary v i x) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < bary v i (x + ε • u) := by
  have hfun : (fun ε : ℝ => bary v i (x + ε • u)) =
      fun ε => bary v i x + ε * ⟪grad v i, u⟫ := by
    funext ε
    exact bary_add_smul_linear v i x u ε
  have hcont : ContinuousAt (fun ε : ℝ => bary v i x + ε * ⟪grad v i, u⟫) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hev := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).eventually_lt
    hcont (by simpa using hx)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with ε hε
  change 0 < (fun ε : ℝ => bary v i (x + ε • u)) ε
  rw [hfun]
  exact hε

/-- The splitting perimeter at parameter zero is twice the spanning segment. -/
private theorem acuteSplitLength_zero (X Y p q : Point) (r s : ℝ) :
    acuteSplitLength X Y p q r s 0 = 2 * dist X Y := by
  simp only [acuteSplitLength, zero_smul, add_zero, dist_self, add_zero]
  rw [dist_comm Y X, two_mul]

/-- The perimeter of the split triangle is the splitting expression. -/
private theorem trianglePerimeter_split_eq (X Y p q : Point) (r s ε : ℝ) :
    trianglePerimeter (X, Y + ε • (r • p), Y + ε • (s • q)) =
      acuteSplitLength X Y p q r s ε := by
  dsimp only [trianglePerimeter, acuteSplitLength]
  rw [dist_comm X (Y + ε • (r • p)), dist_comm (Y + ε • (s • q)) X]
  ring

/-- A negative right derivative at zero produces strict decrease at small positive times. -/
private theorem eventually_lt_of_rightDeriv_neg {f : ℝ → ℝ} {d : ℝ}
    (hder : HasDerivWithinAt f d (Set.Ici 0) 0) (hd : d < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), f ε < f 0 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hder
  have hs : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨h0, hne⟩
      exact lt_of_le_of_ne h0 (fun h0x : (0 : ℝ) = x => hne h0x.symm)
    · intro h
      exact ⟨h.le, h.ne'⟩
  rw [hs] at ht
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), slope f 0 ε < 0 :=
    ht.eventually (Iio_mem_nhds hd)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  have hpos' : (0 : ℝ) < ε := hpos
  have hslope : slope f 0 ε = (f ε - f 0) / ε := by
    simp only [slope_def_field, sub_zero]
  rw [hslope] at hε
  have hmul : (f ε - f 0) / ε * ε < 0 := mul_neg_of_neg_of_pos hε hpos'
  rw [div_mul_cancel₀ _ hpos'.ne'] at hmul
  linarith

/-- The acute-end splitting has strictly negative right derivative at zero. -/
private theorem acuteEnd_deriv_neg {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    ∃ d' : ℝ, d' < 0 ∧
      HasDerivWithinAt (acuteSplitLength X Y p q r s) d' (Set.Ici 0) 0 := by
  have hcd : c ≠ d := h.four.cd
  have hγmem : γ ∈ Set.Ioo 0 Real.pi := by
    rw [h.opening]
    exact dihedral_mem_Ioo v hv c d hcd
  have hγlt : γ < Real.pi / 2 := by
    rw [← Real.arccos_cos hγmem.1.le hγmem.2.le]
    exact Real.arccos_lt_pi_div_two.mpr h.acute
  have hφlt : φ < Real.pi / 2 := by linarith [h.angle_sum, h.psi_pos, hγlt]
  have hψlt : ψ < Real.pi / 2 := by linarith [h.angle_sum, h.phi_pos, hγlt]
  have hφnonneg : 0 ≤ Real.cos φ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h.phi_pos], hφlt⟩).le
  have hψnonneg : 0 ≤ Real.cos ψ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h.psi_pos], hψlt⟩).le
  have hne : Y ≠ X := by
    intro hYX
    have hdist := h.feet.distance
    rw [hYX, dist_self] at hdist
    have hw := width_pos v hv
    linarith
  exact acuteSplitLength_slope_neg hne h.r_pos h.s_pos h.angle_sum h.acute
    hφnonneg hψnonneg h.balance h.hp h.hq h.wall_angle h.p_proj h.q_proj

/-- For small positive parameters the splitting length is below the doubled span. -/
private theorem acuteEnd_eventually_lt {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      acuteSplitLength X Y p q r s ε < 2 * dist X Y := by
  obtain ⟨d, hd, hder⟩ := acuteEnd_deriv_neg hv h
  have hev := eventually_lt_of_rightDeriv_neg hder hd
  have hzero := acuteSplitLength_zero X Y p q r s
  filter_upwards [hev] with ε hε
  rwa [hzero] at hε

/-- For small positive parameters the split triangle is admissible. -/
private theorem acuteEnd_eventually_feasible {v : Face → Point}
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      FeasibleTriangle v (X, Y + ε • (r • p), Y + ε • (s • q)) := by
  have hfY := acuteEnd_faces_Y h
  have hYa := acuteEnd_bary_Y_a h
  have hYb := acuteEnd_bary_Y_b h
  have hYc : bary v c Y = 0 := mem_faces.mp (by rw [hfY]; simp)
  have hYd : bary v d Y = 0 := mem_faces.mp (by rw [hfY]; simp)
  have hevPa := eventually_bary_pos_split (v := v) (i := a) (x := Y) (u := r • p) hYa
  have hevPb := eventually_bary_pos_split (v := v) (i := b) (x := Y) (u := r • p) hYb
  have hevQa := eventually_bary_pos_split (v := v) (i := a) (x := Y) (u := s • q) hYa
  have hevQb := eventually_bary_pos_split (v := v) (i := b) (x := Y) (u := s • q) hYb
  filter_upwards [hevPa, hevPb, hevQa, hevQb, self_mem_nhdsWithin] with ε hPa hPb hQa hQb hεpos
  let P : Point := Y + ε • (r • p)
  let Q : Point := Y + ε • (s • q)
  change FeasibleTriangle v (X, P, Q)
  have hPc : bary v c P = 0 := by
    dsimp only [P]
    rw [bary_add_smul_linear v c Y (r • p) ε, real_inner_smul_right, h.p_wall_c, hYc]
    ring
  have hPd : bary v d P = ε * r * ⟪grad v d, p⟫ := by
    dsimp only [P]
    rw [bary_add_smul_linear v d Y (r • p) ε, real_inner_smul_right, hYd, zero_add]
    ring
  have hQd : bary v d Q = 0 := by
    dsimp only [Q]
    rw [bary_add_smul_linear v d Y (s • q) ε, real_inner_smul_right, h.q_wall_d, hYd]
    ring
  have hQc : bary v c Q = ε * s * ⟪grad v c, q⟫ := by
    dsimp only [Q]
    rw [bary_add_smul_linear v c Y (s • q) ε, real_inner_smul_right, hYc, zero_add]
    ring
  have hPinside : Inside v P := by
    intro i
    rcases four_label_cases h.four i with rfl | rfl | rfl | rfl
    · exact hPa.le
    · exact hPb.le
    · rw [hPc]
    · rw [hPd]
      exact (mul_pos (mul_pos hεpos h.r_pos) h.p_inward_d).le
  have hQinside : Inside v Q := by
    intro i
    rcases four_label_cases h.four i with rfl | rfl | rfl | rfl
    · exact hQa.le
    · exact hQb.le
    · rw [hQc]
      exact (mul_pos (mul_pos hεpos h.s_pos) h.q_inward_c).le
    · rw [hQd]
  refine ⟨h.feet.inside_left, hPinside, hQinside,
    ⟨a, b, h.active, h.xa, h.xb⟩, ?_⟩
  intro i
  rcases four_label_cases h.four i with rfl | rfl | rfl | rfl
  · exact Or.inl h.xa
  · exact Or.inl h.xb
  · exact Or.inr (Or.inl (mem_faces.mpr hPc))
  · exact Or.inr (Or.inr (mem_faces.mpr hQd))

/-- Splitting an acute end of an opposite-edge common perpendicular at positive
wall speeds balancing the sines produces an admissible triangle strictly
shorter than the doubled span. -/
theorem acuteEnd_exists_short_cycle {v : Face → Point} (hv : AffineIndependent ℝ v)
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s) :
    ∃ ε : ℝ, 0 < ε ∧
      FeasibleTriangle v (X, Y + ε • (r • p), Y + ε • (s • q)) ∧
      trianglePerimeter (X, Y + ε • (r • p), Y + ε • (s • q)) < 2 * dist X Y := by
  have hevf := acuteEnd_eventually_feasible h
  have hevl := acuteEnd_eventually_lt hv h
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε ∧ FeasibleTriangle v (X, Y + ε • (r • p), Y + ε • (s • q)) ∧
        trianglePerimeter (X, Y + ε • (r • p), Y + ε • (s • q)) < 2 * dist X Y := by
    filter_upwards [hevf, hevl, self_mem_nhdsWithin] with ε hf hl hpos
    refine ⟨hpos, hf, ?_⟩
    rwa [trianglePerimeter_split_eq X Y p q r s ε]
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨ε, hε.1, hε.2.1, hε.2.2⟩

/-- A collinear minimizing cycle whose one end is active and whose other end
is acute cannot exist.  The acute end is split into its two walls, producing
a strictly shorter admissible cycle while the active end stays fixed. -/
theorem collinear_acuteEnd_not_cycleMinimizer {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple} (hmin : CycleMinimizer v t)
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s)
    {i k : Fin 3} (hik : i ≠ k) (hXi : corner t i = X) (hYk : corner t k = Y)
    (hcol : ∀ m : Fin 3, corner t m ∈ segment ℝ X Y) : False := by
  obtain ⟨l, hli, hlk⟩ := fin3_third hik
  have hperm := trianglePerimeter_perm t hik hli.symm hlk.symm
  have hsum := collinear_seg_dist (x := X) (y := Y) (z := corner t l) (hcol l)
  have hper : trianglePerimeter t = 2 * dist X Y := by
    rw [hperm, hXi, hYk, dist_comm Y (corner t l)]
    linarith [hsum]
  obtain ⟨ε, _, hfeas, hshort⟩ := acuteEnd_exists_short_cycle hv h
  have hle := hmin.2 _ (feasibleTriangle_cycleFeasible hfeas)
  rw [hper] at hle
  linarith

/-- The same contradiction with the corners of the cycle given existentially. -/
theorem collinear_acuteEnd_not_cycleMinimizer' {v : Face → Point}
    (hv : AffineIndependent ℝ v) {t : Triple} (hmin : CycleMinimizer v t)
    {a b c d : Face} {X Y p q : Point} {γ φ ψ r s : ℝ}
    (h : AcuteEndSplit v a b c d X Y p q γ φ ψ r s)
    (hcornerX : ∃ i : Fin 3, corner t i = X)
    (hcornerY : ∃ k : Fin 3, corner t k = Y)
    (hcol : ∀ m : Fin 3, corner t m ∈ segment ℝ X Y) : False := by
  obtain ⟨i, hXi⟩ := hcornerX
  obtain ⟨k, hYk⟩ := hcornerY
  have hik : i ≠ k := by
    intro hik
    subst k
    have hXY : X = Y := hXi.symm.trans hYk
    have hdist := h.feet.distance
    rw [hXY, dist_self] at hdist
    have hw := width_pos v hv
    linarith
  exact collinear_acuteEnd_not_cycleMinimizer hv hmin h hik hXi hYk hcol

end HearingTetrahedra.FirstActive
