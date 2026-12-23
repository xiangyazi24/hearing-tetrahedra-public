import HearingTetrahedra.Wave.RowEvaluation.PoleFront
import HearingTetrahedra.Wave.RowEvaluation.AltitudeApexTieSilent
import HearingTetrahedra.Wave.RowEvaluation.AltitudeLinkFront

/-!
# The front of the cap gap at an optical azimuth

At the apex of the altitude band with one tie the azimuth is optical. The front of the gap of
the wedge cut by a plane is minus the wedge front at the point reflected in the cut, which has a
pole. So it is again a kernel `poleKernel`, with the reflection in the incoming placement and
with the densities of the opposite sign.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {ν ψ φ τ a₀ T : ℝ}

/-- The reflection in the cut of the wedge placed by `e`. -/
def capMirror (e : Point ≃ᵃⁱ[ℝ] Point) : Point ≃ᵃⁱ[ℝ] Point :=
  (e.trans (flipCoord 2).toAffineIsometryEquiv).trans e.symm

/-- The reflection in the cut, read in the coordinates of the wedge. -/
theorem apply_capMirror (e : Point ≃ᵃⁱ[ℝ] Point) (x : Point) :
    e (capMirror e x) = flipCoord 2 (e x) := by
  change e (e.symm (flipCoord 2 (e x))) = _
  rw [e.apply_symm_apply]

/-- The reflection of the second position and the change of sign of the densities. -/
theorem poleKernel_reflect (ν : Dir → Point) (M : Point × Dir → ℝ) (n : Dir → ℂ) (q : ℝ × ℝ → ℂ)
    (σ : Point → Point) (l : ℝ) (x : Point × Point) :
    poleKernel τ ν (fun p => M (σ p.1, p.2)) (-n) (-q) l x =
      -poleKernel τ ν M n q l (x.1, σ x.2) := by
  have h1 (d : Dir) : poleTerm τ ν (fun p => M (σ p.1, p.2)) (-n) l x.2 x.1 d =
      -poleTerm τ ν M n l (σ x.2) x.1 d := by
    simp only [poleTerm, dirPhase, Pi.neg_apply, neg_div, mul_neg]
  have h2 (p : ℝ × ℝ) : wave l (dirPhase ν (fun p => M (σ p.1, p.2)) x.1 x.2 (polePlane τ p)) *
      (-q) p = -(wave l (dirPhase ν M x.1 (σ x.2) (polePlane τ p)) * q p) := by
    simp only [dirPhase, Pi.neg_apply, mul_neg]
  have h3 (a b : ℂ) : (-a + -b) / 2 = -((a + b) / 2) := by ring
  simp only [poleKernel, poleWave, h1, h2, h3, integral_neg]
  ring

/-- **The front of the cap gap at an optical azimuth.** The points `y` and `z` lie above the cut,
on the rays at the azimuths `ψ` and `φ` through the edge. The azimuths are optical for the sign
`τ`. The front of the product model, for a time window at the length of the ray through the edge
which is reflected in the cut, is a kernel with a pole. -/
theorem exists_hasFront_apexCapPole (front : WedgeFrontPole) (regular : ModelsRegular) {β : ℝ}
    (hβ : β ∈ Ioo 0 Real.pi)
    (hsin : Real.sin (Real.pi * (Real.pi / β)) ≠ 0) (hψ : ψ ∈ Ioo 0 β) (hφ : φ ∈ Ioo 0 β)
    (hτ : τ = 1 ∨ τ = -1)
    (hopt : Real.cos (Real.pi / β * (ψ - τ * φ)) = Real.cos (Real.pi * (Real.pi / β)))
    (e : Point ≃ᵃⁱ[ℝ] Point) {s : ℝ → ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1)
    (haT : a₀ ^ 2 < T) {X Y ℓ : ℝ} (hX : 0 < X) (hY : 0 < Y) {y z : Point}
    (hy : radialPart ψ (e y) = Y) (hy1 : angularPart ψ (e y) = 0)
    (hz : radialPart φ (e z) = X) (hz1 : angularPart φ (e z) = 0)
    (hy2 : 0 < e y 2) (hz2 : 0 < e z 2)
    (hℓ : ℓ = Real.sqrt ((Y + X) ^ 2 + (e y 2 + e z 2) ^ 2)) (ha : (e y 2 + e z 2) / ℓ = a₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ρ₁ : ℝ → ℝ) (bc : Dir → ℝ) (n : Dir → ℂ) (δ t₁ : ℝ), 0 < δ ∧ 0 < t₁ ∧
      ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁ ∧ (∀ u, |u - ℓ| ≤ t₁ → ρ₁ u = 1) ∧
      ContDiff ℝ ∞ bc ∧ tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₀ ∧ bc =ᶠ[𝓝 ![a₀, 0, 0]] 1 ∧
      (∀ v, poleCoord τ v ≠ 0 →
        n v = twoDensity (Real.pi / β) ψ φ bc v * (poleCoord τ v : ℂ)) ∧
      ContDiff ℝ ∞ n ∧ tsupport n ⊆ Metric.closedBall ![a₀, 0, 0] ε₀ ∧
      ContDiff ℝ ∞ (poleHalf τ bc) ∧
      tsupport (poleHalf τ bc) ⊆ Metric.closedBall (a₀, 0) ε₀ ∧
      HasFront ((WaveModel.edgeProduct β).modes e) (fun u => (ρ₁ u : ℂ))
        (poleKernel τ (edgeDir e s ψ)
          (fun p => twoShift e s ψ φ (capMirror e p.1, p.2)) (-n) (-poleHalf τ bc)) y z δ := by
  have hflip : e y 2 - flipCoord 2 (e z) 2 = e y 2 + e z 2 := by
    simp [flipCoord_apply]
  have hpz : planePart (flipCoord 2 (e z)) = (X : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← planePart_of_parts hz hz1]
    simp [planePart, flipCoord_apply]
  have hν : Real.pi / β ≠ 0 := (div_pos Real.pi_pos hβ.1).ne'
  have hreg : Real.cos (Real.pi / β * (ψ + τ * φ)) ≠ Real.cos (Real.pi * (Real.pi / β)) := by
    intro h
    rcases hτ with rfl | rfl
    · rw [one_mul] at h hopt
      exact not_both_optical hβ.1 hψ hφ hopt h
    · rw [neg_one_mul, sub_neg_eq_add] at hopt
      rw [neg_one_mul, ← sub_eq_add_neg] at h
      exact not_both_optical hβ.1 hψ hφ h hopt
  obtain ⟨ε₁, hε₁, hfront⟩ := front β hβ hsin ψ hψ φ hφ τ hτ hopt Y X hY hX (e y) (flipCoord 2 (e z))
    (planePart_of_parts hy hy1) hpz ℓ (by rw [hflip]; exact hℓ)
  rw [hflip, ha] at hfront
  obtain ⟨ε₂, hε₂, hnum⟩ := exists_poleNumer (a₀ := a₀) hτ (haT.trans hT) hν hsin hopt hreg
  let O : Set Dir := {v | v 0 ^ 2 + v 1 ^ 2 < T ∧ v 0 ^ 2 + v 2 ^ 2 < T}
  have hq (j : Fin 3) : Continuous fun v : Dir => v 0 ^ 2 + v j ^ 2 := by fun_prop
  have hO : IsOpen O := (isOpen_lt (hq 1) continuous_const).inter
    (isOpen_lt (hq 2) continuous_const)
  have h0 : (![a₀, 0, 0] : Dir) ∈ O := by
    change a₀ ^ 2 + 0 ^ 2 < T ∧ a₀ ^ 2 + 0 ^ 2 < T
    norm_num
    exact haT
  obtain ⟨ε₃, hε₃, hball⟩ := Metric.isOpen_iff.mp hO _ h0
  let ε := min ε₀ (min ε₁ (min ε₂ ε₃))
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ (lt_min hε₂ hε₃))
  obtain ⟨bc, b1, _, b3, r, hr, b4⟩ := exists_cutoff (![a₀, 0, 0] : Dir) hε
  have m0 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₀ :=
    b3.trans (Metric.ball_subset_ball (min_le_left _ _))
  have m1 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₁ :=
    b3.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have m2 : tsupport bc ⊆ Metric.ball ![a₀, 0, 0] ε₂ := b3.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have m3 : tsupport bc ⊆ O := (b3.trans (Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).trans hball
  have hone : bc =ᶠ[𝓝 ![a₀, 0, 0]] 1 := by
    filter_upwards [Metric.closedBall_mem_nhds _ hr] with v hv
    exact b4 v hv
  obtain ⟨n, n1, n2, n3⟩ := hnum bc b1 m2
  obtain ⟨p1, p2⟩ := poleHalf_facts hT b1 (m0.trans Metric.ball_subset_closedBall)
    fun v hv => (m3 hv).1
  set D := Real.sqrt ((Y + X) ^ 2 + (e y 2 - e z 2) ^ 2) with hD
  have hDℓ : D < ℓ := by
    rw [hℓ, hD]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith [mul_pos hy2 hz2]
  set g := min ε₁ ((ℓ - D) / 2) with hg
  have hg0 : 0 < g := lt_min hε₁ (half_pos (sub_pos.mpr hDℓ))
  obtain ⟨ρ₁, w1, t₁, ht₁, w2⟩ := exists_window ℓ hg0
  have w1' : WindowCutoff ρ₁ ℓ ε₁ :=
    { w1 with
      support := w1.support.trans (Ioo_subset_Ioo (by linarith [min_le_left ε₁ ((ℓ - D) / 2)])
        (by linarith [min_le_left ε₁ ((ℓ - D) / 2)])) }
  have hρ : ContDiff ℝ ∞ ρ₁ := contDiff_infty.mpr w1.smooth
  have hlow : tsupport ρ₁ ⊆ Ioi ((D + ℓ) / 2) := fun t ht => by
    have h3 := (w1.support ht).1
    have h4 := min_le_right ε₁ ((ℓ - D) / 2)
    exact mem_Ioi.mpr (by linarith)
  obtain ⟨δ₁, hδ₁, f1⟩ := hfront ρ₁ w1' bc b1 m1 hone
  obtain ⟨δ₂, hδ₂, f2⟩ := exists_capDirectSilent_of_window hβ hψ hφ hY hX
    (planePart_of_parts hy hy1) (planePart_of_parts hz hz1)
    (L₀ := (D + ℓ) / 2) (by rw [← hD]; linarith) hρ w1.compact hlow
  set δ := min (min δ₁ δ₂) (min (e y 2) (e z 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hy2 hz2)
  have hf := hasFront_of_tested (K := fun l z => principalFront τ (Real.pi / β) ψ φ bc l z.1 z.2 +
    halfOptical τ ψ φ bc l z.1 z.2) f1
  have hcap := hasFront_edgeProduct (δ := δ) (regular (.wedge β) hβ _)
    (Complex.ofRealCLM.contDiff.comp hρ) (w1.compact.comp_left Complex.ofReal_zero)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (HasFront.mono f2 ((min_le_left _ _).trans (min_le_right _ _)))
    (HasFront.mono hf ((min_le_left _ _).trans (min_le_left _ _)))
  have hpl := hcap.placeProduct e
  rw [AffineIsometryEquiv.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply] at hpl
  have hK : (fun (l : ℝ) (x : Point × Point) =>
      -(principalFront τ (Real.pi / β) ψ φ bc l (e x.1) (flipCoord 2 (e x.2)) +
        halfOptical τ ψ φ bc l (e x.1) (flipCoord 2 (e x.2)))) =
      poleKernel τ (edgeDir e s ψ) (fun p => twoShift e s ψ φ (capMirror e p.1, p.2)) (-n)
        (-poleHalf τ bc) := by
    funext l x
    rw [← apply_capMirror e x.2, poleKernel_reflect (τ := τ) (edgeDir e s ψ) (twoShift e s ψ φ) n
      (poleHalf τ bc) (capMirror e) l x]
    exact congrArg Neg.neg
      (front_poleKernel e hs hτ (fun v hv => m3 (subset_tsupport bc hv)) n3 l (x.1, capMirror e x.2))
  refine ⟨ρ₁, bc, n, δ, t₁, hδ0, ht₁, hρ, w1.compact, w2, b1, m0, hone,
    n3, n1, n2.trans (m0.trans Metric.ball_subset_closedBall), p1, p2, ?_⟩
  rw [← hK]
  exact hpl

end HearingTetrahedra.Wave.RowEvaluation
