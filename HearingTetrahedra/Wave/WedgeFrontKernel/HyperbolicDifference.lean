import HearingTetrahedra.Wave.WedgeFrontKernel.SheetComparison
import HearingTetrahedra.Wave.WedgeFrontKernel.SpectralReduction

/-!
# The cosine kernel near a diffracted ray

If the reference azimuths are not optical and the time window is small, the direct and the
reflected rays do not meet the window. The cosine kernel is then the difference of two integrals
over hyperbolic paths.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.RowEvaluation

namespace HearingTetrahedra.Wave.WedgeFrontKernel

/-- The four relative azimuths of the direct and the reflected rays stay away from the
optical ones by `c`. -/
def RayGap (ν c s s' p : ℝ) : Prop :=
  c < 1 - Real.cos (ν * (s + p)) ∧ c < 1 - Real.cos (ν * (s - p)) ∧
    c < 1 - Real.cos (ν * (s' + p)) ∧ c < 1 - Real.cos (ν * (s' - p))

/-- At regular azimuths the gap is positive at the straight angle. -/
theorem exists_rayGap {ν s s' : ℝ} (hs : RegularAzimuth ν s) (hs' : RegularAzimuth ν s') :
    ∃ c : ℝ, 0 < c ∧ RayGap ν c s s' (-Real.pi) ∧ RayGap ν c s s' Real.pi := by
  obtain ⟨a1, a2⟩ := hs.one_sub_cos_pos
  obtain ⟨a3, a4⟩ := hs'.one_sub_cos_pos
  have e (t : ℝ) : Real.cos (ν * (t - Real.pi)) = Real.cos (ν * (Real.pi - t)) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  have hlt (t : ℝ) (h1 : 0 < 1 - Real.cos (ν * (Real.pi + t)))
      (h2 : 0 < 1 - Real.cos (ν * (Real.pi - t))) : ∃ c : ℝ, 0 < c ∧
        c < 1 - Real.cos (ν * (Real.pi + t)) ∧ c < 1 - Real.cos (ν * (Real.pi - t)) := by
    obtain ⟨c, h3, h4⟩ := exists_between (lt_min h1 h2)
    exact ⟨c, h3, h4.trans_le (min_le_left _ _), h4.trans_le (min_le_right _ _)⟩
  obtain ⟨c, hc, c1, c2⟩ := hlt s a1 a2
  obtain ⟨c', hc', c3, c4⟩ := hlt s' a3 a4
  have b1 := (min_le_left c c').trans_lt c1
  have b2 := (min_le_left c c').trans_lt c2
  have b3 := (min_le_right c c').trans_lt c3
  have b4 := (min_le_right c c').trans_lt c4
  refine ⟨min c c', lt_min hc hc', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [← sub_eq_add_neg, e]
    · rwa [sub_neg_eq_add, add_comm s]
    · rwa [← sub_eq_add_neg, e]
    · rwa [sub_neg_eq_add, add_comm s']
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [add_comm s]
    · rwa [e]
    · rwa [add_comm s']
    · rwa [e]

/-- The gap condition is open in the azimuths and the angle. -/
theorem isOpen_rayGap (ν c : ℝ) :
    IsOpen {t : ℝ × ℝ × ℝ | RayGap ν c t.1 t.2.1 t.2.2} := by
  have h1 : Continuous fun t : ℝ × ℝ × ℝ => 1 - Real.cos (ν * (t.1 + t.2.2)) := by fun_prop
  have h2 : Continuous fun t : ℝ × ℝ × ℝ => 1 - Real.cos (ν * (t.1 - t.2.2)) := by fun_prop
  have h3 : Continuous fun t : ℝ × ℝ × ℝ => 1 - Real.cos (ν * (t.2.1 + t.2.2)) := by fun_prop
  have h4 : Continuous fun t : ℝ × ℝ × ℝ => 1 - Real.cos (ν * (t.2.1 - t.2.2)) := by fun_prop
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt continuous_const h2).inter
    ((isOpen_lt continuous_const h3).inter (isOpen_lt continuous_const h4)))

/-- The gap condition holds in a product neighbourhood. -/
theorem exists_rayGap_nhds {ν c s s' p : ℝ} (h : RayGap ν c s s' p) :
    ∃ A ∈ 𝓝 s, ∃ B ∈ 𝓝 s', ∃ V ∈ 𝓝 p, ∀ a ∈ A, ∀ b ∈ B, ∀ q ∈ V, RayGap ν c a b q := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have h0 : (s, s', p) ∈ {t : ℝ × ℝ × ℝ | RayGap ν c t.1 t.2.1 t.2.2} := ⟨g1, g2, g3, g4⟩
  have h1 := (isOpen_rayGap ν c).mem_nhds h0
  obtain ⟨A, hA, T, hT, h2⟩ := mem_nhds_prod_iff.mp h1
  obtain ⟨B, hB, V, hV, h3⟩ := mem_nhds_prod_iff.mp hT
  refine ⟨A, hA, B, hB, V, hV, fun a ha b hb q hq => ?_⟩
  have h4 : (b, q) ∈ T := h3 (mk_mem_prod hb hq)
  have h5 : (a, b, q) ∈ {t : ℝ × ℝ × ℝ | RayGap ν c t.1 t.2.1 t.2.2} := h2 (mk_mem_prod ha h4)
  obtain ⟨k1, k2, k3, k4⟩ := h5
  exact ⟨k1, k2, k3, k4⟩

/-- A ray along a circular path is as long as the straight path only at the straight
angle. -/
theorem eq_neg_pi_of_length {q : FrontParam} (hr : 0 < q.1) (hr' : 0 < q.2.1) {p : ℝ}
    (hp : p ∈ Icc (-Real.pi) 0)
    (h : Real.sqrt (lengthSquare q (-Real.cos p)) = straightLength q) : p = -Real.pi := by
  have hπ := Real.pi_pos
  have h1 := mul_pos hr hr'
  have h3 : 0 ≤ lengthSquare q (-Real.cos p) := by
    have h4 : 0 ≤ q.1 * q.2.1 * (1 - Real.cos p) :=
      mul_nonneg h1.le (sub_nonneg.mpr (Real.cos_le_one p))
    unfold lengthSquare
    nlinarith [sq_nonneg (q.1 - q.2.1), sq_nonneg q.2.2.1]
  have h5 : lengthSquare q (-Real.cos p) = lengthSquare q 1 := by
    have h4 : straightLength q ^ 2 = lengthSquare q 1 :=
      Real.sq_sqrt (lengthSquare_pos hr hr' one_pos).le
    rw [← h4, ← h, Real.sq_sqrt h3]
  have h6 : Real.cos p = -1 := by
    have h7 : 2 * (q.1 * q.2.1) * (-Real.cos p - 1) = 0 := by
      unfold lengthSquare at h5
      linear_combination h5
    have h8 := (mul_eq_zero.mp h7).resolve_left (by positivity)
    linarith
  have h8 : Real.cos (-p) = Real.cos Real.pi := by rw [Real.cos_neg, h6, Real.cos_pi]
  have h9 := Real.injOn_cos ⟨by linarith [hp.2], by linarith [hp.1]⟩ ⟨hπ.le, le_refl _⟩ h8
  linarith

/-- The length of a ray along a circular path is continuous in all parameters. -/
theorem continuous_rayDefect (l : ℝ) : Continuous fun z : (FrontParam × ℝ) × ℝ =>
    Real.sqrt (lengthSquare z.1.1 (-Real.cos z.2)) - l := by
  have c1 : Continuous fun z : (FrontParam × ℝ) × ℝ => z.1.1.1 := by fun_prop
  have c2 : Continuous fun z : (FrontParam × ℝ) × ℝ => z.1.1.2.1 := by fun_prop
  have c3 : Continuous fun z : (FrontParam × ℝ) × ℝ => z.1.1.2.2.1 := by fun_prop
  have c4 : Continuous fun z : (FrontParam × ℝ) × ℝ => -Real.cos z.2 :=
    (Real.continuous_cos.comp continuous_snd).neg
  have c5 : Continuous fun z : (FrontParam × ℝ) × ℝ => z.1.1.1 ^ 2 + z.1.1.2.1 ^ 2 +
      z.1.1.2.2.1 ^ 2 + 2 * (z.1.1.1 * z.1.1.2.1) * -Real.cos z.2 :=
    (((c1.pow 2).add (c2.pow 2)).add (c3.pow 2)).add
      ((continuous_const.mul (c1.mul c2)).mul c4)
  exact c5.sqrt.sub continuous_const

/-- Short rays along the circular paths have angles near the straight one. -/
theorem exists_ray_radius {w₀ : FrontParam × ℝ} (hr : 0 < w₀.1.1) (hr' : 0 < w₀.1.2.1)
    {V : Set ℝ} (hV : V ∈ 𝓝 (-Real.pi)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 w₀, ∀ p ∈ Icc (-Real.pi) 0,
      |Real.sqrt (lengthSquare w.1 (-Real.cos p)) - straightLength w₀.1| < ε → p ∈ V := by
  obtain ⟨ε, hε, h1⟩ := exists_level_radius (p₀ := w₀) (isCompact_Icc (a := -Real.pi) (b := 0))
    (isOpen_interior (s := V)) (continuous_rayDefect (straightLength w₀.1)) fun p hp h => by
      rw [eq_neg_pi_of_length hr hr' hp (sub_eq_zero.mp h)]
      exact mem_interior_iff_mem_nhds.mpr hV
  exact ⟨ε, hε, h1.mono fun w hw p hp h => interior_subset (hw p hp h)⟩

/-- The gap condition at the reference parameters holds nearby. -/
theorem eventually_rayGap {ν c : ℝ} {w₀ : FrontParam × ℝ} {p : ℝ}
    (h : RayGap ν c w₀.1.2.2.2 w₀.2 p) : ∃ V ∈ 𝓝 p, ∀ᶠ w : FrontParam × ℝ in 𝓝 w₀,
      ∀ q ∈ V, RayGap ν c w.1.2.2.2 w.2 q := by
  obtain ⟨A, hA, B, hB, V, hV, h1⟩ := exists_rayGap_nhds h
  have c1 : Continuous fun w : FrontParam × ℝ => w.1.2.2.2 := by fun_prop
  refine ⟨V, hV, ?_⟩
  filter_upwards [c1.continuousAt.preimage_mem_nhds hA,
    continuous_snd.continuousAt.preimage_mem_nhds hB] with w hw1 hw2 q hq
  exact h1 _ hw1 _ hw2 q hq

/-- For small time windows the direct and the reflected rays inside the window have
relative azimuths away from the optical ones. -/
theorem exists_ray_window {ν : ℝ} {w₀ : FrontParam × ℝ} (hr : 0 < w₀.1.1) (hr' : 0 < w₀.1.2.1)
    (hs : RegularAzimuth ν w₀.1.2.2.2) (hs' : RegularAzimuth ν w₀.2) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 w₀,
      RayGap ν c w.1.2.2.2 w.2 Real.pi ∧ ∀ p ∈ Icc (-Real.pi) 0,
        |Real.sqrt (lengthSquare w.1 (-Real.cos p)) - straightLength w₀.1| < ε →
          RayGap ν c w.1.2.2.2 w.2 p := by
  obtain ⟨c, hc, g1, g2⟩ := exists_rayGap hs hs'
  obtain ⟨V, hV, h1⟩ := eventually_rayGap g1
  obtain ⟨V', hV', h2⟩ := eventually_rayGap g2
  obtain ⟨ε, hε, h3⟩ := exists_ray_radius hr hr' hV
  refine ⟨c, hc, ε, hε, ?_⟩
  filter_upwards [h1, h2, h3] with w w1 w2 w3
  exact ⟨w2 _ (mem_of_mem_nhds hV'), fun p hp h => w1 p (w3 p hp h)⟩

/-- The cosine kernel near a diffracted ray is a difference of two integrals over
hyperbolic paths. -/
theorem cosine_kernel_eq {β : ℝ} (hβ : β ∈ Ioo 0 Real.pi) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (h0 : tsupport ρ ⊆ Ioi 0) {x y : Point} (hx : x ∈ wedgeSet β)
    (hy : y ∈ wedgeSet β) (hrx : 0 < ‖planePart x‖) (hry : 0 < ‖planePart y‖) {c : ℝ}
    (hc0 : 0 < c)
    (hs : RegularAzimuth (Real.pi / β) (pairParam 0 0 1 x y).1.2.2.2)
    (hs' : RegularAzimuth (Real.pi / β) (pairParam 0 0 (-1) x y).1.2.2.2)
    (hgap : RayGap (Real.pi / β) c (pairParam 0 0 1 x y).1.2.2.2
      (pairParam 0 0 (-1) x y).1.2.2.2 Real.pi)
    (hray : ∀ p ∈ Icc (-Real.pi) 0,
      Real.sqrt (lengthSquare (pairParam 0 0 1 x y).1 (-Real.cos p)) ∈ tsupport ρ →
        RayGap (Real.pi / β) c (pairParam 0 0 1 x y).1.2.2.2
          (pairParam 0 0 (-1) x y).1.2.2.2 p) (K : ℝ) :
    spectralKernel β (cosineTransform (timeTest ρ K)) x y =
      hyperbolicSide (Real.pi / β) ρ (pairParam 0 0 1 x y).1 K -
        hyperbolicSide (Real.pi / β) ρ (pairParam 0 0 (-1) x y).1 K := by
  have hts := tsupport_timeTest_subset ρ K
  have hφc : HasCompactSupport (timeTest ρ K) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hts
  have hneg (t : ℝ) : Real.cos (Real.pi / β * (Real.pi - t)) =
      Real.cos (Real.pi / β * (t - Real.pi)) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  obtain ⟨g1, g2, g3, g4⟩ := hgap
  have h1 := wedge_front_exact hβ (contDiff_timeTest hρ K) hφc (hts.trans h0) hx hy hrx hry
    (s := (pairParam 0 0 1 x y).1.2.2.2) (s' := (pairParam 0 0 (-1) x y).1.2.2.2)
    (by simp [pairParam]) (by simp [pairParam]) rfl rfl hc0
    (fun p hp hne q hq => by
      have h2 : Real.sqrt (lengthSquare (pairParam 0 0 1 x y).1 (-Real.cos p)) ∈ tsupport ρ := by
        by_contra h3
        refine hne (rayKernel_eq_zero fun h4 => h3 (hts ?_))
        convert h4 using 2
        simp only [lengthSquare, pairParam]
        ring
      obtain ⟨k1, k2, k3, k4⟩ := hray p (Ioc_subset_Icc_self hp) h2
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact k1.le
      · exact k2.le
      · exact k3.le
      · exact k4.le)
    (fun q hq => by
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [add_comm Real.pi]
        exact g1.le
      · rw [hneg]
        exact g2.le
      · rw [add_comm Real.pi]
        exact g3.le
      · rw [hneg]
        exact g4.le)
  rw [spectralKernel, h1, hyperbolicSide, hyperbolicSide]
  obtain ⟨c1, s1⟩ := hyperbolic_integrand_regular (ν := Real.pi / β) hρ hc h0
    (p := (pairParam 0 0 1 x y).1) hrx hry hs K
  obtain ⟨c2, s2⟩ := hyperbolic_integrand_regular (ν := Real.pi / β) hρ hc h0
    (p := (pairParam 0 0 (-1) x y).1) hrx hry hs' K
  rw [← integral_sub ((c1.integrable_of_hasCompactSupport s1).const_mul 2).integrableOn
    ((c2.integrable_of_hasCompactSupport s2).const_mul 2).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e1 : ‖planePart x‖ ^ 2 + ‖planePart y‖ ^ 2 + (x 2 - y 2) ^ 2 +
      2 * (‖planePart x‖ * ‖planePart y‖) * Real.cosh u =
        lengthSquare (pairParam 0 0 1 x y).1 (Real.cosh u) := rfl
  have e2 : lengthSquare (pairParam 0 0 (-1) x y).1 (Real.cosh u) =
      lengthSquare (pairParam 0 0 1 x y).1 (Real.cosh u) := rfl
  beta_reduce
  rw [e1, e2]
  ring

end HearingTetrahedra.Wave.WedgeFrontKernel
