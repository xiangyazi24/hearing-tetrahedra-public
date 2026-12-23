import HearingTetrahedra.Wave.OrbitCover.AltitudeExhaustOpen

/-!
# Rays that meet the active edge of a width tie

Tied ends. At a tie the base and one planar face meet in the active edge. A closed ray of length
two that starts on this edge and otherwise touches only the two orthogonal faces is the common
perpendicular of the active edge and the opposite edge. Both heights over the orthogonal faces
are affine off their faces, and the sum of their squares is a quadratic polynomial of the time,
so both heights vanish exactly at half time.
-/

noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.FirstActive
open ProductEndpoint
open HearingTetrahedra.Wave.PeriodicTrace
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.OrbitCover

/-- An affine function that is known at the ends of an interval. -/
theorem AffineOff.chord {f b : ℝ → ℝ} (h : AffineOff f b) {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u)
    (hu : u ≤ 2) (hpos : ∀ t ∈ Ioo s u, 0 < b t) :
    ∀ t ∈ Icc s u, (u - s) * f t = (u - t) * f s + (t - s) * f u := by
  obtain ⟨c, m, h1⟩ := h s u hs hsu hu hpos
  intro t ht
  rw [h1 t ht, h1 s ⟨le_rfl, hsu.le⟩, h1 u ⟨hsu.le, le_rfl⟩]
  ring

/-- Two heights over orthogonal faces along a closed path whose squared distance to the common
edge is `μ + (1 - t) ^ 2`. -/
structure HingeReturn (a b μ : ℝ) (f g : ℝ → ℝ) : Prop where
  /-- The first weight. -/
  a_pos : 0 < a
  /-- The second weight. -/
  b_pos : 0 < b
  /-- The least squared distance is not negative. -/
  μ_nonneg : 0 ≤ μ
  /-- Continuity of the first height. -/
  cont_f : Continuous f
  /-- Continuity of the second height. -/
  cont_g : Continuous g
  /-- The first height is not negative. -/
  nonneg_f : ∀ t, 0 ≤ f t
  /-- The second height is not negative. -/
  nonneg_g : ∀ t, 0 ≤ g t
  /-- The squared distance to the edge. -/
  radius : ∀ t ∈ Icc (0 : ℝ) 2, a * f t ^ 2 + b * g t ^ 2 = μ + (1 - t) ^ 2
  /-- The start is off the first face. -/
  start_f : 0 < f 0
  /-- The start is off the second face. -/
  start_g : 0 < g 0
  /-- The first height closes. -/
  close_f : f 2 = f 0
  /-- The second height closes. -/
  close_g : g 2 = g 0
  /-- The affine law for the first height. -/
  affine_f : AffineOff f f
  /-- The affine law for the second height. -/
  affine_g : AffineOff g g
  /-- The first face is touched. -/
  touch_f : ∃ t ∈ Ioo (0 : ℝ) 2, f t = 0
  /-- The second face is touched. -/
  touch_g : ∃ t ∈ Ioo (0 : ℝ) 2, g t = 0

namespace HingeReturn

variable {a b μ : ℝ} {f g : ℝ → ℝ}

/-- The two heights exchanged. -/
theorem swap (H : HingeReturn a b μ f g) : HingeReturn b a μ g f where
  a_pos := H.b_pos
  b_pos := H.a_pos
  μ_nonneg := H.μ_nonneg
  cont_f := H.cont_g
  cont_g := H.cont_f
  nonneg_f := H.nonneg_g
  nonneg_g := H.nonneg_f
  radius t ht := by rw [add_comm]; exact H.radius t ht
  start_f := H.start_g
  start_g := H.start_f
  close_f := H.close_g
  close_g := H.close_f
  affine_f := H.affine_g
  affine_g := H.affine_f
  touch_f := H.touch_g
  touch_g := H.touch_f

/-- The reversed heights. -/
theorem reverse (H : HingeReturn a b μ f g) :
    HingeReturn a b μ (fun t => f (2 - t)) fun t => g (2 - t) where
  a_pos := H.a_pos
  b_pos := H.b_pos
  μ_nonneg := H.μ_nonneg
  cont_f := H.cont_f.comp (continuous_const.sub continuous_id)
  cont_g := H.cont_g.comp (continuous_const.sub continuous_id)
  nonneg_f _ := H.nonneg_f _
  nonneg_g _ := H.nonneg_g _
  radius t ht := by
    rw [H.radius (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ring
  start_f := by simpa only [sub_zero, H.close_f] using H.start_f
  start_g := by simpa only [sub_zero, H.close_g] using H.start_g
  close_f := by simp only [sub_self, sub_zero, H.close_f]
  close_g := by simp only [sub_self, sub_zero, H.close_g]
  affine_f := H.affine_f.reverse
  affine_g := H.affine_g.reverse
  touch_f := by
    obtain ⟨t, ht, h⟩ := H.touch_f
    exact ⟨2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa only [sub_sub_cancel] using h⟩
  touch_g := by
    obtain ⟨t, ht, h⟩ := H.touch_g
    exact ⟨2 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa only [sub_sub_cancel] using h⟩

/-- The first face is not touched strictly before the second one. -/
theorem not_first (H : HingeReturn a b μ f g) {T U : ℝ} (hT0 : 0 < T) (hTU : T < U) (hU2 : U < 2)
    (hT : f T = 0) (hU : g U = 0) (hf : ∀ t ∈ Ico 0 T, 0 < f t) (hg : ∀ t ∈ Ico 0 U, 0 < g t) :
    False := by
  have ha := H.a_pos
  have hb := H.b_pos
  have hU0 : 0 < U := hT0.trans hTU
  have cf := H.affine_f.chord le_rfl hT0 (by linarith) fun t ht => hf t ⟨ht.1.le, ht.2⟩
  have cg := H.affine_g.chord le_rfl hU0 hU2.le fun t ht => hg t ⟨ht.1.le, ht.2⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, f 0 = σ * T := ⟨f 0 / T, (div_mul_cancel₀ _ hT0.ne').symm⟩
  obtain ⟨η, hη⟩ : ∃ η, g 0 = η * U := ⟨g 0 / U, (div_mul_cancel₀ _ hU0.ne').symm⟩
  have hσ0 : 0 < σ := by
    have h := H.start_f
    rw [hσ] at h
    exact (mul_pos_iff_of_pos_right hT0).mp h
  have hη0 : 0 < η := by
    have h := H.start_g
    rw [hη] at h
    exact (mul_pos_iff_of_pos_right hU0).mp h
  have ff (t : ℝ) (ht : t ∈ Icc 0 T) : f t = σ * (T - t) := by
    have h := cf t ht
    rw [hT, hσ] at h
    exact mul_left_cancel₀ hT0.ne' (by linarith)
  have fg (t : ℝ) (ht : t ∈ Icc 0 U) : g t = η * (U - t) := by
    have h := cg t ht
    rw [hU, hη] at h
    exact mul_left_cancel₀ hU0.ne' (by linarith)
  have q0 := H.radius 0 ⟨le_rfl, by norm_num⟩
  have q1 := H.radius (T / 2) ⟨by linarith, by linarith⟩
  have q2 := H.radius T ⟨hT0.le, by linarith⟩
  rw [ff 0 ⟨le_rfl, hT0.le⟩, fg 0 ⟨le_rfl, hU0.le⟩] at q0
  rw [ff _ ⟨by linarith, by linarith⟩, fg _ ⟨by linarith, by linarith⟩] at q1
  rw [ff T ⟨hT0.le, le_rfl⟩, fg T ⟨hT0.le, hTU.le⟩] at q2
  have k2 : a * σ ^ 2 + b * η ^ 2 = 1 := by
    have h : T ^ 2 * (a * σ ^ 2 + b * η ^ 2 - 1) = 0 := by
      linear_combination 2 * q0 - 4 * q1 + 2 * q2
    have := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith
  have k1 : a * σ ^ 2 * T + b * η ^ 2 * U = 1 := by
    have h : T * (a * σ ^ 2 * T + b * η ^ 2 * U - 1) = 0 := by
      linear_combination (q0 - q2) / 2 + T ^ 2 / 2 * k2
    have := (mul_eq_zero.mp h).resolve_left hT0.ne'
    linarith
  have k0 : a * σ ^ 2 * T ^ 2 + b * η ^ 2 * U ^ 2 = μ + 1 := by linear_combination q0
  have hsq (t : ℝ) (ht : t ∈ Icc 0 U) : f t ^ 2 = (σ * (T - t)) ^ 2 := by
    have h := H.radius t ⟨ht.1, by linarith [ht.2]⟩
    rw [fg t ht] at h
    refine mul_left_cancel₀ ha.ne' ?_
    linear_combination h - k0 + 2 * t * k1 - t ^ 2 * k2
  have hfU (t : ℝ) (ht : t ∈ Ioc T U) : f t = σ * (t - T) := by
    have h := hsq t ⟨by linarith [ht.1], ht.2⟩
    refine (sq_eq_sq₀ (H.nonneg_f t) (mul_nonneg hσ0.le (by linarith [ht.1]))).mp ?_
    rw [h]
    ring
  have hpos (t : ℝ) (ht : t ∈ Ioo T 2) : 0 < f t := by
    by_contra! hneg
    have hzero := le_antisymm hneg (H.nonneg_f t)
    set p := min ((T + t) / 2) ((T + U) / 2) with hp
    have p1 : T < p := lt_min (by linarith [ht.1]) (by linarith)
    have p2 : p < t := (min_le_left _ _).trans_lt (by linarith [ht.1])
    have p3 : p ≤ U := (min_le_right _ _).trans (by linarith)
    have hfp : 0 < f p := by
      rw [hfU p ⟨p1, p3⟩]
      exact mul_pos hσ0 (by linarith)
    obtain ⟨S, hS0, hSt, hS, hSpos⟩ := exists_first_zero (b := fun u => f (p + u))
      (H.cont_f.comp (continuous_const.add continuous_id)) (by simpa using hfp) (s := t - p)
      (by linarith) (by simp only [add_sub_cancel]; exact hneg)
    have hall (u : ℝ) (hu : u ∈ Ioo T (p + S)) : 0 < f u := by
      rcases le_or_gt u p with h | h
      · rw [hfU u ⟨hu.1, h.trans p3⟩]
        exact mul_pos hσ0 (by linarith [hu.1])
      · have h1 := hSpos (u - p) ⟨by linarith, by linarith [hu.2]⟩
        simpa only [add_sub_cancel] using h1
    have h1 := H.affine_f.chord hT0.le (by linarith) (by linarith [ht.2]) hall p
      ⟨p1.le, by linarith⟩
    rw [hT, show f (p + S) = 0 from hS, mul_zero, mul_zero, add_zero] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by linarith)
    exact hfp.ne' h2
  have h1 := H.affine_f.chord hT0.le (by linarith) le_rfl hpos U ⟨hTU.le, hU2.le⟩
  rw [hT, hfU U ⟨hTU, le_rfl⟩, H.close_f, hσ] at h1
  have h2 : σ * (U - T) * ((2 - T) - T) = 0 := by linear_combination h1
  have h3 : T = 1 := by
    have := (mul_eq_zero.mp h2).resolve_left (mul_pos hσ0 (by linarith)).ne'
    linarith
  rw [h3] at k1 hTU
  have h4 : b * η ^ 2 * (U - 1) = 0 := by linear_combination k1 - k2
  have h5 : 0 < b * η ^ 2 * (U - 1) := mul_pos (by positivity) (by linarith)
  exact h5.ne' h4

/-- Both heights vanish at half time and are affine before it. -/
theorem half (H : HingeReturn a b μ f g) :
    μ = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 * (1 - t) ∧ g t = g 0 * (1 - t) := by
  obtain ⟨s, hs, hfs⟩ := H.touch_f
  obtain ⟨u, hu, hgu⟩ := H.touch_g
  obtain ⟨T, hT0, hTs, hT, hf⟩ := exists_first_zero H.cont_f H.start_f hs.1.le hfs.le
  obtain ⟨U, hU0, hUu, hU, hg⟩ := exists_first_zero H.cont_g H.start_g hu.1.le hgu.le
  have hTU : T = U := by
    rcases lt_trichotomy T U with h | h | h
    · exact (H.not_first hT0 h (hUu.trans_lt hu.2) hT hU hf hg).elim
    · exact h
    · exact (H.swap.not_first hU0 h (hTs.trans_lt hs.2) hU hT hg hf).elim
  have h1 := H.radius T ⟨hT0.le, hTs.trans hs.2.le⟩
  rw [hT, show g T = 0 by rw [hTU]; exact hU] at h1
  have h2 := H.μ_nonneg
  have h3 : μ = 0 := by nlinarith [sq_nonneg (1 - T)]
  have h4 : T = 1 := by
    have h5 : (1 - T) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff two_ne_zero |>.mp h5
    linarith
  refine ⟨h3, fun t ht => ?_⟩
  rw [← hTU, h4] at hU hg
  rw [h4] at hT hf
  have cf := H.affine_f.chord le_rfl one_pos one_le_two (fun t ht => hf t ⟨ht.1.le, ht.2⟩) t ht
  have cg := H.affine_g.chord le_rfl one_pos one_le_two (fun t ht => hg t ⟨ht.1.le, ht.2⟩) t ht
  rw [hT] at cf
  rw [hU] at cg
  constructor <;> linarith

end HingeReturn

namespace ProductChart

variable {v : Face → Point} (G : ProductGeometry v)

/-- The second planar normal has second coordinate one. -/
theorem inner_k_dualK : ⟪altitudeNormals v G.k, dualK G⟫ = 1 := by
  rw [inner_dualK, inner_kj, inner_kk, div_eq_one_iff_eq (gram_pos G).ne', gram]
  ring

/-- The first planar normal has second coordinate zero. -/
theorem inner_j_dualK : ⟪altitudeNormals v G.j, dualK G⟫ = 0 := by
  rw [inner_dualK, inner_jk, inner_jj]
  ring

/-- Two vectors with the same axial coordinate, the same first planar height and the same second
planar coordinate are equal. -/
theorem ext_mixed {r s : Point} (hj : ⟪r, altitudeNormals v G.j⟫ = ⟪s, altitudeNormals v G.j⟫)
    (ha : ⟪r, G.axis⟫ = ⟪s, G.axis⟫) (hk : ⟪r, dualK G⟫ = ⟪s, dualK G⟫) : r = s := by
  have hF := coneForm G
  have h1 : sqJ G ≠ 0 := by
    have := hF.guard_x
    have := hF.X_pos
    exact ne_of_gt (by linarith)
  refine ext_heights G hj ?_ ha
  rw [inner_dualK, inner_dualK, hj, div_left_inj' (gram_pos G).ne'] at hk
  exact mul_left_cancel₀ h1 (by linarith)

variable {y : Path}

/-- A closed ray of length two that starts on the active edge of the tie at the second planar
normal, and off this edge touches only the two orthogonal faces, is the tied common
perpendicular. -/
theorem eq_perpendicular (htie : sqK G = 2 * pairing G) (h : RayLaws v 2 y)
    (h0 : bary v 0 (y 0) = 0) (hk0 : bary v G.k.succ (y 0) = 0)
    (hi0 : 0 < bary v G.i.succ (y 0)) (hj0 : 0 < bary v G.j.succ (y 0))
    (hfree : ∀ t ∈ Ioo (0 : ℝ) 2, 0 < bary v 0 (y t) ∧ 0 < bary v G.k.succ (y t)) :
    y = path G 1 := by
  have hF := coneForm G
  have hs := G.scale_pos
  have hx : 0 < sqJ G := by linarith [hF.guard_x, hF.X_pos]
  have hunit := hF.unit
  have h2 : y 2 = y 0 := by
    have h3 := h.periodic 0
    rwa [zero_add] at h3
  have hax (x : Point) : ⟪x, altitudeNormals v G.i⟫ = G.scale * ⟪x, G.axis⟫ := by
    rw [G.axial_normal, real_inner_smul_right]
  have hindex (m : Face) : m = 0 ∨ m = G.i.succ ∨ m = G.j.succ ∨ m = G.k.succ := by
    refine Fin.cases (Or.inl rfl) (fun l => Or.inr ?_) m
    have h1 := G.hij
    have h2 := G.hik
    have h3 := G.hjk
    have h4 : l = G.i ∨ l = G.j ∨ l = G.k := by omega
    rcases h4 with rfl | rfl | rfl <;> simp
  have hc (e : Point) : Continuous fun t => ⟪y t - v 0, e⟫ :=
    (y.continuous.sub continuous_const).inner continuous_const
  have hoff {I : Set Face} (hi : ∀ t ∈ Ioo (0 : ℝ) 2, G.i.succ ∉ I → 0 < bary v G.i.succ (y t))
      (hj : ∀ t ∈ Ioo (0 : ℝ) 2, G.j.succ ∉ I → 0 < bary v G.j.succ (y t)) :
      ∀ t ∈ Ioo (0 : ℝ) 2, y t ∈ offFaces v I := by
    intro t ht m hm
    rcases hindex m with rfl | rfl | rfl | rfl
    · exact (hfree t ht).1
    · exact hi t ht hm
    · exact hj t ht hm
    · exact (hfree t ht).2
  have hgrad (l : Fin 3) (e : Point) : ⟪grad v l.succ, e⟫ = ⟪altitudeNormals v l, e⟫ := rfl
  obtain ⟨c, m, k1⟩ := h.affine {G.i.succ, G.j.succ} (dualK G) (fun k hk => by
    rcases hk with rfl | hk
    · rw [hgrad, G.axial_normal, real_inner_smul_left, (inner_axis_dual G).2, mul_zero]
    · rw [mem_singleton_iff.mp hk, hgrad, inner_j_dualK]) 0 2 two_pos
    (hoff (fun _ _ h => absurd (Or.inl rfl) h) fun _ _ h => absurd (Or.inr rfl) h)
  have k2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : ⟪y t - v 0, dualK G⟫ = ⟪y 0 - v 0, dualK G⟫ := by
    have g1 := k1 0 ⟨le_rfl, by norm_num⟩
    have g2 := k1 2 ⟨by norm_num, le_rfl⟩
    rw [h2] at g2
    rw [inner_sub_left, inner_sub_left, k1 t ht]
    linear_combination -g1 + t / 2 * (g1 - g2)
  obtain ⟨c', m', r1⟩ := h.radial {G.i.succ, G.j.succ} (v 0) (fun k hk => by
    rcases hk with rfl | hk
    · rw [bary_side, sub_self, inner_zero_left]
    · rw [mem_singleton_iff.mp hk, bary_side, sub_self, inner_zero_left]) 0 2 two_pos
    (hoff (fun _ _ h => absurd (Or.inl rfl) h) fun _ _ h => absurd (Or.inr rfl) h)
  have r2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      ‖y t - v 0‖ ^ 2 = ‖y 0 - v 0‖ ^ 2 - 1 + (1 - t) ^ 2 := by
    have g1 := r1 0 ⟨le_rfl, by norm_num⟩
    have g2 := r1 2 ⟨by norm_num, le_rfl⟩
    rw [h2] at g2
    rw [r1 t ht]
    linear_combination -g1 + t / 2 * (g1 - g2)
  set f : ℝ → ℝ := fun t => ⟪y t - v 0, G.axis⟫ with hf
  set g : ℝ → ℝ := fun t => ⟪y t - v 0, altitudeNormals v G.j⟫ with hg
  have hnorm (t : ℝ) : ‖y t - v 0‖ ^ 2 = 1 * f t ^ 2 + (sqJ G)⁻¹ * g t ^ 2 +
      (sqK G - pairing G ^ 2 / sqJ G) * ⟪y t - v 0, dualK G⟫ ^ 2 := by
    have g1 := height_j G (y t - v 0)
    rw [norm_sq_eq G, hf, hg]
    simp only
    rw [← g1]
    field_simp
    ring
  have haff (l : Fin 3) (e : Point) (he : ∀ m : Face, m ≠ 0 → m ≠ G.k.succ → m ≠ l.succ →
      ⟪grad v m, e⟫ = 0) :
      AffineOff (fun t => ⟪y t - v 0, e⟫) fun t => ⟪y t - v 0, altitudeNormals v l⟫ := by
    intro s u hs' hsu hu hpos
    obtain ⟨c, m, h1⟩ := h.affine {k | k ≠ 0 ∧ k ≠ G.k.succ ∧ k ≠ l.succ} e
      (fun k hk => he k hk.1 hk.2.1 hk.2.2) s u hsu fun t ht k hk => by
        have ht' : t ∈ Ioo (0 : ℝ) 2 := ⟨hs'.trans_lt ht.1, ht.2.trans_le hu⟩
        by_cases a1 : k = 0
        · rw [a1]; exact (hfree t ht').1
        by_cases a2 : k = G.k.succ
        · rw [a2]; exact (hfree t ht').2
        have a3 : k = l.succ := by
          by_contra a4
          exact hk ⟨a1, a2, a4⟩
        rw [a3, bary_side]
        exact hpos t ht
    refine ⟨c - ⟪v 0, e⟫, m, fun t ht => ?_⟩
    simp only [inner_sub_left, h1 t ht]
    ring
  have htouch (l : Fin 3) (hl : 0 < bary v l.succ (y 0)) :
      ∃ t ∈ Ioo (0 : ℝ) 2, bary v l.succ (y t) = 0 := by
    obtain ⟨t, ht⟩ := h.touches l.succ
    obtain ⟨u, hu, hyu⟩ := h.periodic.exists_mem_Ico₀ two_pos t
    rw [hyu] at ht
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h3 => ?_, hu.2⟩, ht⟩
    rw [← h3] at ht
    exact hl.ne' ht
  have z0 : G.scale * f 0 + g 0 = 1 := by
    rw [bary_base, G.base_decomposition, inner_add_right, inner_add_right,
      real_inner_smul_right] at h0
    rw [bary_side] at hk0
    rw [hk0] at h0
    linarith
  have hq0 : ⟪y 0 - v 0, dualK G⟫ = pairing G * g 0 / gram G := by
    rw [bary_side] at hk0
    rw [inner_dualK, hk0, mul_zero, add_zero]
  set μ := ‖y 0 - v 0‖ ^ 2 - 1 -
    (sqK G - pairing G ^ 2 / sqJ G) * ⟪y 0 - v 0, dualK G⟫ ^ 2 with hμ
  have hμ1 : μ = (f 0 - G.scale) ^ 2 + (g 0 - sqJ G) ^ 2 / sqJ G := by
    have h3 : sqJ G + G.scale ^ 2 = 1 := by linarith
    rw [hμ, hnorm 0]
    field_simp
    linear_combination 2 * sqJ G * z0 - sqJ G * h3
  have H : HingeReturn 1 (sqJ G)⁻¹ μ f g :=
    { a_pos := one_pos
      b_pos := inv_pos.mpr hx
      μ_nonneg := by
        rw [hμ1]
        positivity
      cont_f := hc _
      cont_g := hc _
      nonneg_f := fun t => nonneg_of_mul_nonneg_right (by
        rw [← hax, ← bary_side]
        exact h.inside _ _) hs
      nonneg_g := fun t => by
        change 0 ≤ ⟪y t - v 0, altitudeNormals v G.j⟫
        rw [← bary_side]
        exact h.inside _ _
      radius := fun t ht => by
        have g1 := hnorm t
        rw [r2 t ht, k2 t ht] at g1
        rw [hμ]
        linarith
      start_f := (mul_pos_iff_of_pos_left hs).mp (by
        rw [← hax, ← bary_side]
        exact hi0)
      start_g := by
        change 0 < ⟪y 0 - v 0, altitudeNormals v G.j⟫
        rw [← bary_side]
        exact hj0
      close_f := by simp only [hf, h2]
      close_g := by simp only [hg, h2]
      affine_f := fun s u a1 a2 a3 a4 => haff G.i G.axis (fun m b1 b2 b3 => by
        rcases hindex m with rfl | rfl | rfl | rfl
        · exact absurd rfl b1
        · exact absurd rfl b3
        · rw [hgrad, real_inner_comm, G.orthogonal_j]
        · exact absurd rfl b2) s u a1 a2 a3 fun t ht => by
          change 0 < ⟪y t - v 0, altitudeNormals v G.i⟫
          rw [hax]
          exact mul_pos hs (a4 t ht)
      affine_g := haff G.j _ fun m b1 b2 b3 => by
        rcases hindex m with rfl | rfl | rfl | rfl
        · exact absurd rfl b1
        · rw [hgrad, G.axial_normal, real_inner_smul_left, G.orthogonal_j, mul_zero]
        · exact absurd rfl b3
        · exact absurd rfl b2
      touch_f := by
        obtain ⟨t, ht, h3⟩ := htouch G.i hi0
        rw [bary_side, hax] at h3
        exact ⟨t, ht, (mul_eq_zero.mp h3).resolve_left hs.ne'⟩
      touch_g := by
        obtain ⟨t, ht, h3⟩ := htouch G.j hj0
        rw [bary_side] at h3
        exact ⟨t, ht, h3⟩ }
  obtain ⟨m0, m1⟩ := H.half
  obtain ⟨-, m2⟩ := H.reverse.half
  simp only [sub_zero, H.close_f, H.close_g] at m2
  rw [m0] at hμ1
  have n1 : 0 ≤ (g 0 - sqJ G) ^ 2 / sqJ G := by positivity
  have f0 : f 0 = G.scale := by
    have h3 : (f 0 - G.scale) ^ 2 = 0 := by linarith [sq_nonneg (f 0 - G.scale)]
    linarith [(pow_eq_zero_iff two_ne_zero).mp h3]
  have g0 : g 0 = sqJ G := by
    rw [f0] at z0
    linarith
  have hmember (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : Point) (a1 : ⟪r, G.axis⟫ = f 0 * (1 - t))
      (a2 : ⟪r, altitudeNormals v G.j⟫ = g 0 * (1 - t))
      (a3 : ⟪r, dualK G⟫ = ⟪y 0 - v 0, dualK G⟫) : r = member G 1 t := by
    have b1 : min t (1 - (1 : ℝ)) = 0 := by rw [sub_self, min_eq_right ht.1]
    have b2 : max 0 (t - (1 - (1 : ℝ))) = t := by rw [sub_self, sub_zero, max_eq_right ht.1]
    apply ext_mixed G
    · rw [a2, g0, member, if_pos zero_le_one, inner_flight, b1, b2, inner_sub_left, inner_nj,
        inner_kj, inner_drift_j]
      ring
    · have h4 : ⟪altitudeNormals v G.k, G.axis⟫ = 0 := by rw [real_inner_comm, G.orthogonal_k]
      rw [a1, f0, member, if_pos zero_le_one, inner_flight, b1, b2, inner_sub_left, h4, inner_na,
        inner_drift_a]
      ring
    · rw [a3, hq0, g0, member, if_pos zero_le_one, inner_flight, b1, b2, inner_sub_left,
        inner_n_dualK, inner_k_dualK, inner_dualK G (drift G), inner_drift_j, inner_drift_k]
      have h4 := (gram_pos G).ne'
      field_simp
      rw [gram, htie]
      ring
  have hhalf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      y t - v 0 = member G 1 t ∧ y (2 - t) - v 0 = member G 1 t :=
    ⟨hmember t ht _ (m1 t ht).1 (m1 t ht).2 (k2 t ⟨ht.1, by linarith [ht.2]⟩),
      hmember t ht _ (m2 t ht).1 (m2 t ht).2 (k2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩
  refine ContinuousMap.ext fun t => ?_
  rw [path_apply, eq_foldTime h.periodic (fun t ht => sub_left_injective (b := v 0)
    ((hhalf t ht).2.trans (hhalf t ht).1.symm)) t, ← (hhalf _ (foldTime_mem t)).1,
    add_sub_cancel]

end ProductChart

end HearingTetrahedra.Wave.OrbitCover
