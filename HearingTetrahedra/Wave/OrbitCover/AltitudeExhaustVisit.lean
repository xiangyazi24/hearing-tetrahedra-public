import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustRays

/-!
# Rays through the vertex or through the active edge

In a normalized product chart a closed ray of length two through the product vertex is the
altitude. At a width tie a closed ray of length two through a point of the active edge is the
tied end of the family: the lengths of its three legs between the edge and the two orthogonal
faces are bounded below by three unit covectors, and all bounds are attained.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector of length at most `l` whose component along a unit vector is at least `l`. -/
theorem eq_smul_of_le_inner {d U : E} {l : ℝ} (hU : ⟪U, U⟫ = 1) (hl : 0 ≤ l) (hd : ‖d‖ ≤ l)
    (h : l ≤ ⟪d, U⟫) : d = l • U := by
  have h1 : ‖d - l • U‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq U, hU, real_inner_smul_right]
    nlinarith [pow_le_pow_left₀ (norm_nonneg d) hd 2]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
    (le_antisymm h1 (sq_nonneg _))))

/-- A closed triangle of length two whose first two corners after the base point are on two
orthogonal faces with unit resultant is run back and forth along the resultant. -/
theorem legs_of_right_wedge {p q d₁ d₂ : E} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : ⟪p, q⟫ = 0)
    (hone : ⟪p, p⟫ + ⟪q, q⟫ = 1) {τ τ' : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ τ') (h2 : τ' ≤ 2)
    (l₁ : ‖d₁‖ ≤ τ) (l₂ : ‖d₂ - d₁‖ ≤ τ' - τ) (l₃ : ‖d₂‖ ≤ 2 - τ')
    (he : -⟪d₁, p⟫ - ⟪d₂, q⟫ = 1) : τ = 1 ∧ d₁ = -(p + q) := by
  have hqp : ⟪q, p⟫ = 0 := (real_inner_comm _ _).trans hpq
  have u₁ : ⟪-(p + q), -(p + q)⟫ = 1 := by
    rw [inner_neg_neg, inner_add_left, inner_add_right, inner_add_right, hpq, hqp]
    linarith
  have u₂ : ⟪p - q, p - q⟫ = 1 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hpq, hqp]
    linarith
  have n₁ : ‖-(p + q)‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at u₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp u₁
  have n₂ : ‖p - q‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at u₂
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp u₂
  have c₁ := real_inner_le_norm d₁ (-(p + q))
  have c₂ := real_inner_le_norm (d₂ - d₁) (p - q)
  have c₃ := real_inner_le_norm d₂ (-(p + q))
  rw [n₁, mul_one] at c₁ c₃
  rw [n₂, mul_one] at c₂
  have s₁ : ⟪d₁, -(p + q)⟫ = -⟪d₁, p⟫ - ⟪d₁, q⟫ := by
    rw [inner_neg_right, inner_add_right]
    ring
  have s₂ : ⟪d₂ - d₁, p - q⟫ = ⟪d₂, p⟫ - ⟪d₂, q⟫ - ⟪d₁, p⟫ + ⟪d₁, q⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have s₃ : ⟪d₂, -(p + q)⟫ = -⟪d₂, p⟫ - ⟪d₂, q⟫ := by
    rw [inner_neg_right, inner_add_right]
    ring
  have e₁ := eq_smul_of_le_inner u₁ h0 l₁ (by linarith)
  have e₂ := eq_smul_of_le_inner u₂ (by linarith) l₂ (by linarith)
  have e₃ := eq_smul_of_le_inner u₁ (by linarith) l₃ (by linarith)
  have hp0 : ⟪p, p⟫ ≠ 0 := inner_self_ne_zero.mpr hp
  have hq0 : ⟪q, q⟫ ≠ 0 := inner_self_ne_zero.mpr hq
  have i₁ := congrArg (fun x : E => ⟪x, p⟫) e₂
  have i₂ := congrArg (fun x : E => ⟪x, q⟫) e₂
  rw [e₁, e₃] at i₁ i₂
  simp only [inner_sub_left, real_inner_smul_left, inner_neg_left, inner_add_left, hpq, hqp]
    at i₁ i₂
  have j₁ : (2 * τ - 2) * ⟪p, p⟫ = 0 := by linear_combination i₁
  have hτ : τ = 1 := by
    have := (mul_eq_zero.mp j₁).resolve_right hp0
    linarith
  have hqτ : (2 * τ' - 2) * ⟪q, q⟫ = 0 := by linear_combination i₂
  have : τ' = 1 := by
    have := (mul_eq_zero.mp hqτ).resolve_right hq0
    linarith
  exact ⟨hτ, by rw [e₁, hτ, one_smul]⟩

namespace ProductChart

variable {v : Face → Point} (G : ProductGeometry v) {y : Path}

/-- A closed ray of length two whose half-period point is at unit distance is run back and forth
along the segment. -/
theorem unit_segment (h : RayLaws v 2 y) {F : Point} (hF : ⟪F, F⟫ = 1) (h1 : y 1 = y 0 - F) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t = y 0 - t • F ∧ y (2 - t) = y 0 - t • F := by
  have key (x : Point) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (k0 : ‖x - y 0‖ ≤ t)
      (k1 : ‖x - y 1‖ ≤ 1 - t) : x = y 0 - t • F := by
    have hF' : ‖F‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hF]
    have e1 : x - y 1 = (x - y 0) + F := by rw [h1]; abel
    have q1 := pow_le_pow_left₀ (norm_nonneg _) k1 2
    have q0 := pow_le_pow_left₀ (norm_nonneg _) k0 2
    rw [e1, norm_add_sq_real, hF'] at q1
    have q2 : ‖(x - y 0) + t • F‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hF',
        real_inner_smul_right]
      have q3 := mul_le_mul_of_nonneg_left q1 ht.1
      have q4 := mul_le_mul_of_nonneg_left q0 (sub_nonneg.mpr ht.2)
      linarith
    have q5 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm q2 (sq_nonneg _)))
    rw [← sub_eq_zero, ← q5]
    abel
  have h2 : y 2 = y 0 := by
    have h3 := h.periodic 0
    rwa [zero_add] at h3
  intro t ht
  constructor
  · refine key _ t ht ?_ ?_
    · have h3 := h.speed t 0
      rwa [sub_zero, abs_of_nonneg ht.1] at h3
    · have h3 := h.speed t 1
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h3
  · refine key _ t ht ?_ ?_
    · have h3 := h.speed (2 - t) 2
      rwa [h2, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1] at h3
    · have h3 := h.speed (2 - t) 1
      rwa [show 2 - t - 1 = 1 - t by ring, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h3

/-- A path of period two that agrees with a member on both halves of the period. -/
theorem eq_path_of_halves (h : RayLaws v 2 y) {s : ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, y t = path G s t ∧ y (2 - t) = path G s t) : y = path G s := by
  refine ContinuousMap.ext fun t => ?_
  have h0 : path G s t = path G s (foldTime t) := by
    rw [path_apply, path_apply, foldTime_eq (foldTime_mem t)]
  rw [h0, ← (hh _ (foldTime_mem t)).1]
  exact eq_foldTime h.periodic (fun t ht => (hh t ht).2.trans (hh t ht).1.symm) t

/-- **A closed ray of length two through the product vertex is the altitude.** -/
theorem mem_of_vertex (h : RayLaws v 2 y) {t : ℝ} (ht : y t = v 0) :
    ∃ c, shiftPath y c = path G 0 := by
  obtain ⟨c, hc⟩ := h.touches 0
  have hn := inner_nn G
  have hu := h.shift c
  set u := shiftPath y c with hudef
  have u0 : bary v 0 (u 0) = 0 := by rw [hudef, shiftPath_apply, zero_add, hc]
  obtain ⟨τ, hτ, hyτ⟩ := hu.periodic.exists_mem_Ico₀ two_pos (t - c)
  have uτ : u τ = v 0 := by rw [← hyτ, hudef, shiftPath_apply, sub_add_cancel, ht]
  have hd : ⟪u 0 - v 0, altitudeBaseNormal v⟫ = 1 := by
    rw [bary_base] at u0
    linarith
  have n1 : ‖altitudeBaseNormal v‖ = 1 := norm_altitudeBaseNormal G.height
  have hlen : 1 ≤ ‖u 0 - v 0‖ := by
    have h1 := real_inner_le_norm (u 0 - v 0) (altitudeBaseNormal v)
    rwa [hd, n1, mul_one] at h1
  have e1 := hu.speed 0 τ
  have e2 := hu.speed 2 τ
  have u2 : u 2 = u 0 := by
    have h3 := hu.periodic 0
    rwa [zero_add] at h3
  rw [uτ, zero_sub, abs_neg, abs_of_nonneg hτ.1] at e1
  rw [u2, uτ, abs_of_nonneg (by linarith [hτ.2])] at e2
  have hτ1 : τ = 1 := by linarith
  have hfoot := eq_smul_of_le_inner hn zero_le_one (hτ1 ▸ e1) hd.ge
  rw [one_smul] at hfoot
  have hseg := unit_segment hu hn (by rw [← hτ1, uτ, ← hfoot, sub_sub_cancel])
  refine ⟨c, eq_path_of_halves G hu fun s hs => ?_⟩
  have h1 : path G 0 s = u 0 - s • altitudeBaseNormal v := by
    rw [first_flight le_rfl hs (by linarith [hs.2]), ← hfoot]
    module
  rw [h1]
  exact hseg s hs

/-- **At a tie, a closed ray of length two through a point of the active edge is the tied end.** -/
theorem mem_of_edge (htie : sqK G = 2 * pairing G) (h : RayLaws v 2 y) {c : ℝ}
    (h0 : bary v 0 (y c) = 0) (hk : bary v G.k.succ (y c) = 0) :
    shiftPath y c = path G 1 := by
  have hF := coneForm G
  have hs := G.scale_pos
  have hu := h.shift c
  set u := shiftPath y c with hudef
  have u0 : bary v 0 (u 0) = 0 := by rw [hudef, shiftPath_apply, zero_add, h0]
  have uk : bary v G.k.succ (u 0) = 0 := by rw [hudef, shiftPath_apply, zero_add, hk]
  set p := altitudeNormals v G.i with hp
  set q := altitudeNormals v G.j with hq
  have hpp : ⟪p, p⟫ = G.scale ^ 2 := by
    rw [hp, G.axial_normal, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, G.norm_axis]
    ring
  have hqq : ⟪q, q⟫ = sqJ G := inner_jj G
  have hpq : ⟪p, q⟫ = 0 := by
    rw [hp, G.axial_normal, real_inner_smul_left, G.orthogonal_j, mul_zero]
  have hx : 0 < sqJ G := by linarith [hF.guard_x, hF.X_pos]
  have hone : ⟪p, p⟫ + ⟪q, q⟫ = 1 := by
    rw [hpp, hqq]
    linarith [hF.unit]
  have hp0 : p ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hpp
    exact (pow_pos hs 2).ne hpp
  have hq0 : q ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hqq
    exact hx.ne hqq
  have hres : altitudeBaseNormal v - altitudeNormals v G.k = p + q := by
    rw [G.base_decomposition, hp, G.axial_normal]
    abel
  have hsum : ⟪u 0 - v 0, p⟫ + ⟪u 0 - v 0, q⟫ = 1 := by
    rw [bary_base] at u0
    rw [bary_side] at uk
    rw [← inner_add_right, ← hres, inner_sub_right, uk]
    linarith
  have u2 : u 2 = u 0 := by
    have h3 := hu.periodic 0
    rwa [zero_add] at h3
  obtain ⟨a, ha⟩ := hu.touches G.i.succ
  obtain ⟨b, hb⟩ := hu.touches G.j.succ
  obtain ⟨α, hα, hyα⟩ := hu.periodic.exists_mem_Ico₀ two_pos a
  obtain ⟨β, hβ, hyβ⟩ := hu.periodic.exists_mem_Ico₀ two_pos b
  rw [hyα, bary_side] at ha
  rw [hyβ, bary_side] at hb
  have da : ⟪u α - u 0, p⟫ = -⟪u 0 - v 0, p⟫ := by
    rw [← sub_sub_sub_cancel_right (u α) (u 0) (v 0), inner_sub_left, ha, zero_sub]
  have db : ⟪u β - u 0, q⟫ = -⟪u 0 - v 0, q⟫ := by
    rw [← sub_sub_sub_cancel_right (u β) (u 0) (v 0), inner_sub_left, hb, zero_sub]
  have first (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 2) : ‖u t - u 0‖ ≤ t := by
    have h3 := hu.speed t 0
    rwa [sub_zero, abs_of_nonneg ht.1] at h3
  have last (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 2) : ‖u t - u 0‖ ≤ 2 - t := by
    have h3 := hu.speed t 2
    rwa [u2, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h3
  have mid {s t : ℝ} (hst : s ≤ t) : ‖(u t - u 0) - (u s - u 0)‖ ≤ t - s := by
    have h3 := hu.speed t s
    rwa [sub_sub_sub_cancel_right, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  have hturn : u 1 = u 0 - (altitudeBaseNormal v - altitudeNormals v G.k) := by
    rw [hres]
    rcases le_total α β with hle | hle
    · obtain ⟨e1, e2⟩ := legs_of_right_wedge hp0 hq0 hpq hone hα.1 hle hβ.2.le (first α hα)
        (mid hle) (last β hβ) (by rw [da, db]; linarith)
      rw [e1] at e2
      rw [sub_eq_add_neg, ← e2]
      abel
    · obtain ⟨e1, e2⟩ := legs_of_right_wedge hq0 hp0 ((real_inner_comm _ _).trans hpq)
        (by rw [add_comm]; exact hone) hβ.1 hle hα.2.le (first β hβ) (mid hle) (last α hα)
        (by rw [da, db]; linarith)
      rw [e1] at e2
      rw [sub_eq_add_neg, add_comm p q, ← e2]
      abel
  have hunit : ⟪altitudeBaseNormal v - altitudeNormals v G.k,
      altitudeBaseNormal v - altitudeNormals v G.k⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_second htie, one_pow]
  have i1 := hu.inside 1 G.i.succ
  have j1 := hu.inside 1 G.j.succ
  rw [bary_side, hturn, hres, sub_right_comm, inner_sub_left, inner_add_left] at i1 j1
  change 0 ≤ ⟪u 0 - v 0, p⟫ - (⟪p, p⟫ + ⟪q, p⟫) at i1
  change 0 ≤ ⟪u 0 - v 0, q⟫ - (⟪p, q⟫ + ⟪q, q⟫) at j1
  rw [real_inner_comm p q, hpq] at i1
  rw [hpq] at j1
  have ei : ⟪u 0 - v 0, p⟫ = G.scale ^ 2 := by linarith
  have ej : ⟪u 0 - v 0, q⟫ = sqJ G := by linarith
  have hfoot : u 0 - v 0 = altitudeBaseNormal v + drift G := by
    apply ext_heights G
    · rw [inner_add_left, inner_nj, inner_drift_j]
      exact ej.trans (by ring)
    · rw [inner_add_left, inner_nk, inner_drift_k, ← bary_side, uk, htie]
      ring
    · rw [inner_add_left, inner_na, inner_drift_a, add_zero]
      rw [hp, G.axial_normal, real_inner_smul_right, sq] at ei
      exact mul_left_cancel₀ hs.ne' ei
  have hseg := unit_segment hu hunit hturn
  refine eq_path_of_halves G hu fun s hs' => ?_
  have h1 : path G 1 s = u 0 - s • (altitudeBaseNormal v - altitudeNormals v G.k) := by
    rw [tied_apply G hs', ← hfoot]
    abel
  rw [h1]
  exact hseg s hs'

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
