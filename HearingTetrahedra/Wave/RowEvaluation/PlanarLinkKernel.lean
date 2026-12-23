import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFront

/-!
# The kernel of the wedge wave group near a diffracted front that lies in a face

For an opening below `π / 2` and two points on the face of azimuth zero, the cosine kernel and
the tested half-wave operator of the wedge equal the front kernel with both azimuths zero, up to
every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.WedgeFrontKernel

namespace HearingTetrahedra.Wave.RowEvaluation

/-- A point with real plane part lies on the face. -/
private theorem on_face {r : ℝ} {x : Point}
    (h : planePart x = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) : x 1 = 0 := by
  have h1 := congrArg Complex.im h
  simpa [planePart] using h1

/-- The turned face point has azimuth `β`. -/
private theorem planePart_turned {β r : ℝ} {x : Point}
    (h : planePart x = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) :
    planePart (foldTurn β x) = (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
  rw [planePart_foldTurn, h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_comm]

/-- The azimuths zero and `2β` of the double wedge are not optical. -/
private theorem face_regular {β : ℝ} (hβ : β ≠ 0)
    (hν : Real.sin (Real.pi * (Real.pi / (2 * β))) ≠ 0) :
    RegularAzimuth (Real.pi / (2 * β)) (β - β) ∧
      RegularAzimuth (Real.pi / (2 * β)) (β + β) := by
  have h : Real.cos (Real.pi * (Real.pi / (2 * β))) ^ 2 ≠ 1 := fun hc => hν <| by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * (Real.pi / (2 * β)))
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have e : Real.pi / (2 * β) * (β + β) = Real.pi := by
    field_simp
    ring
  unfold RegularAzimuth
  rw [sub_self, mul_zero, Real.cos_zero, e, Real.cos_pi]
  constructor
  · exact fun hc => h (by rw [← hc]; norm_num)
  · exact fun hc => h (by rw [← hc]; norm_num)

/-- **The front at a face, pointwise.** Near a pair of face points the odd kernel of the double
wedge equals the front kernel of the wedge with both azimuths zero, up to rapid decay. -/
theorem rapidNear_faceFront {β : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hν : Real.sin (Real.pi * (Real.pi / (2 * β))) ≠ 0) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {x₀ y₀ : Point} (hx : planePart x₀ = (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
    (hy : planePart y₀ = (r' : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) {ℓ : ℝ}
    (hℓ : ℓ = Real.sqrt ((r + r') ^ 2 + (x₀ 2 - y₀ 2) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ → ℝ, WindowCutoff ρ ℓ ε → ∀ b : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ b → tsupport b ⊆ Metric.ball ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] ε →
        b =ᶠ[𝓝 ![(x₀ 2 - y₀ 2) / ℓ, 0, 0]] 1 →
          (∀ K : ℝ, Continuous fun z : Point × Point =>
            frontKernel (Real.pi / β) 0 0 b K z.1 z.2) ∧
          RapidNear (x₀, y₀) fun z K =>
            oddFaceKernel β (cosineTransform (timeTest ρ K)) z.1 z.2 -
              frontKernel (Real.pi / β) 0 0 b K z.1 z.2 := by
  have hβ0 : β ≠ 0 := hβ.1.ne'
  have hβ2 : 2 * β ∈ Ioo 0 Real.pi := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hmid : β ∈ Ioo 0 (2 * β) := ⟨hβ.1, by linarith [hβ.1]⟩
  obtain ⟨reg, reg'⟩ := face_regular hβ0 hν
  have hℓ' : ℓ = Real.sqrt ((r + r') ^ 2 + (foldTurn β x₀ 2 - foldTurn β y₀ 2) ^ 2) := by
    rw [foldTurn_axial, foldTurn_axial, hℓ]
  obtain ⟨ε, hε, h⟩ := exists_front_window hβ2 hmid hmid reg reg' hr hr'
    (planePart_turned hx) (planePart_turned hy) hℓ'
  simp only [foldTurn_axial] at h
  refine ⟨ε, hε, fun ρ hw b hb hbt hb1 => ?_⟩
  set c : Fin 3 → ℝ := ![(x₀ 2 - y₀ 2) / ℓ, 0, 0] with hcdef
  have hfix : angleFlip c = c := by
    funext i
    fin_cases i <;> simp [angleFlip, hcdef]
  have hb' : ContDiff ℝ ∞ (b ∘ angleFlip) := by
    refine hb.comp (contDiff_pi.mpr fun i => ?_)
    have e : (fun d : Fin 3 → ℝ => angleFlip d i) = fun d => if i = 2 then -d i else d i := by
      funext d
      fin_cases i <;> simp [angleFlip]
    rw [e]
    fin_cases i <;> simp <;> fun_prop
  have hbt' : tsupport (b ∘ angleFlip) ⊆ Metric.ball c ε := by
    rw [tsupport_comp_eq_preimage b angleFlip]
    exact fun d hd => angleFlip_mem_ball (hbt hd)
  have hb1' : b ∘ angleFlip =ᶠ[𝓝 c] 1 := by
    have ht : Tendsto angleFlip (𝓝 c) (𝓝 c) := by
      have h1 := angleFlip.continuous.tendsto c
      rwa [hfix] at h1
    exact hb1.comp_tendsto ht
  obtain ⟨hbc, hbr, hmain⟩ := h ρ hw b hb hbt hb1
  obtain ⟨-, hbr', hmain'⟩ := h ρ hw _ hb' hbt' hb1'
  have hfold (K : ℝ) (z : Point × Point) :=
    frontKernel_face hβ0 hb.continuous hbc hbr hbr' K z.1 z.2
  have m1 : Continuous fun z : Point × Point => (foldTurn β z.1, foldTurn β z.2) :=
    ((continuous_foldTurn β).comp continuous_fst).prodMk
      ((continuous_foldTurn β).comp continuous_snd)
  have m2 : Continuous fun z : Point × Point => (foldTurn β z.1, foldMirror β z.2) :=
    ((continuous_foldTurn β).comp continuous_fst).prodMk
      ((continuous_foldMirror β).comp continuous_snd)
  constructor
  · intro K
    have h1 := (continuous_frontKernel hb.continuous hbc hbr K).comp m1
    have h2 := (continuous_frontKernel (hb.continuous.comp angleFlip.continuous)
      (hbc.comp_homeomorph angleFlip) hbr' K).comp m2
    exact (h1.sub h2).congr (hfold K)
  have v1 := hmain.comp (x₀ := (x₀, y₀)) m1.continuousAt rfl
  have v2 := hmain'.comp (x₀ := (x₀, y₀)) m2.continuousAt
    (by rw [foldMirror_of_face β (on_face hy)])
  refine (v1.sub v2).congr (Eventually.of_forall fun z K _ => ?_)
  rw [oddFaceKernel, ← hfold K z]
  ring

end HearingTetrahedra.Wave.RowEvaluation
