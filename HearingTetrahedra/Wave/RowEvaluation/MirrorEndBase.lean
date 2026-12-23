import HearingTetrahedra.Wave.RowEvaluation.MirrorEndResidue
import HearingTetrahedra.Wave.RowEvaluation.OpticalEndCore
import HearingTetrahedra.Wave.RowEvaluation.PoleEndBase

/-!
# The integral at the base point for every end with a frame of two mirrors

The ends of the optical band, the tied ends of an altitude band and its end at a vertex have the
same integral at the base point: the sum of the two azimuths is a pole, and the directions and
the phase of the front, seen before the motion of the closed path, are those of a frame of two
mirrors. The value is `endSum` times the sign of the path. It follows from a chart of the
directions at the end of the band.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Rigidity HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The frame at the end of a band: the direction of the rays, the direction across the band and
the normal are the first, the third and the second vector of the frame of two mirrors. -/
def endFrame (o : OrthonormalBasis (Fin 3) ℝ Point) : OrthonormalBasis (Fin 3) ℝ Point :=
  o.reindex (Equiv.swap 1 2)

/-- The frame at the end of a band is determined by its vectors. -/
theorem eq_endFrame {f o : OrthonormalBasis (Fin 3) ℝ Point} (h0 : f 0 = o 0) (h1 : f 1 = o 2)
    (h2 : f 2 = o 1) : f = endFrame o := by
  refine DFunLike.ext _ _ fun i => ?_
  rw [endFrame, OrthonormalBasis.reindex_apply]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **The chart at an end with a frame of two mirrors.** For every numerator and every density on
the hyperplane of the pole with small support, where the numerator times the radial component is
even on the closed directions, there is a chart of the directions at the end of the
band, and the value of the chart is `endValue`. -/
def MirrorEndChart : Prop :=
  ∀ (e G : Point ≃ᵃⁱ[ℝ] Point) (ψ φ a b c d X Y : ℝ) (o : OrthonormalBasis (Fin 3) ℝ Point)
    (p₀ : Point), MirrorConstants a b c d → MirrorFrame e ψ φ a b c d X Y o p₀ G → 0 < X + Y →
    ∀ (s : ℝ → ℝ) (T : ℝ), SmoothCosineBelow s T → T < 1 → a ^ 2 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : Dir → ℂ) (q : ℝ × ℝ → ℂ), ContDiff ℝ ∞ n → ContDiff ℝ ∞ q →
        tsupport n ⊆ Metric.ball ![a, 0, 0] ε → tsupport q ⊆ Metric.ball (a, 0) ε →
        (∀ᶠ u in 𝓝 (0 : ℝ), (closedRadius a c d (-u) : ℂ) * n (mirrorClosed a b c d (-u)) =
          (closedRadius a c d u : ℂ) * n (mirrorClosed a b c d u)) →
        ∃ (ξ : Dir → Point) (m : Dir → ℝ) (S S' : Point ≃ₗᵢ[ℝ] Point) (χ : Plane × ℝ → Dir)
          (H : Plane × ℝ → ℂ) (K : ℝ × ℝ → ℂ) (Ψ ζ : Plane × ℝ → ℝ) (ε' : ℝ),
          PoleEndChart (endFrame o) p₀ (pullDir G (edgeDir e s ψ)) ξ m (-1) n q S S' χ H K Ψ ζ
            ε' ∧
          (∀ z u, pullShift G (edgeDir e s ψ) (twoShift e s ψ φ) (z, u) = ⟪ξ u, z⟫ + m u) ∧
          ∀ M k : ℝ, 1 ≤ k → frontConst k * poleEndValue (endFrame o) ξ χ H K Ψ M k =
            endValue (X + Y) a b c d n q M k

/-- **The integral at the base point for every end with a frame of two mirrors.** The support of the
numerator and of the density is chosen first, then the apertures, then the section, and then the
bound of the short delay. The front of the chain, seen before the images of the later gaps, has the
directions and the phase of the frame. -/
def MirrorBaseValue : Prop :=
  ∀ (e G : Point ≃ᵃⁱ[ℝ] Point) (ψ φ a b c d X Y : ℝ) (o : OrthonormalBasis (Fin 3) ℝ Point)
    (p₀ : Point), MirrorConstants a b c d → MirrorFrame e ψ φ a b c d X Y o p₀ G → 0 < X + Y →
    ∀ (s : ℝ → ℝ) (T : ℝ), SmoothCosineBelow s T → T < 1 → a ^ 2 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℕ) (D : EndLink r), D.base = p₀ → D.frame = endFrame o →
        D.sign = -1 → pullDir D.turn D.dir = pullDir G (edgeDir e s ψ) →
        pullShift D.turn D.dir D.shift = pullShift G (edgeDir e s ψ) (twoShift e s ψ φ) →
        ContDiff ℝ ∞ D.numer → ContDiff ℝ ∞ D.plane →
        tsupport D.numer ⊆ Metric.ball ![a, 0, 0] ε → tsupport D.plane ⊆ Metric.ball (a, 0) ε →
        (∀ᶠ u in 𝓝 (0 : ℝ), (closedRadius a c d (-u) : ℂ) * D.numer (mirrorClosed a b c d (-u)) =
          (closedRadius a c d u : ℂ) * D.numer (mirrorClosed a b c d u)) →
        ∀ R₀ : ℝ, 0 < R₀ → ∃ (b₀ b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b₀ D.base R₀ ∧
          IsAperture b₁ D.base R₀ ∧ 0 < r₁ ∧ 0 < size ∧
          (∀ z ∈ Metric.ball D.base r₁, b₀ z = 1 ∧ b₁ z = 1) ∧
          ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step →
            ContDiff ℝ ∞ P.profile → HasCompactSupport P.profile → EndProfile P inner outer →
            outer < size → P.origin = D.base →
            (P.frame 1 = D.frame 1 ∨ P.frame 1 = -D.frame 1) →
            (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
            ∃ η₁ : ℝ, 0 < η₁ ∧ D.BaseValue b₀ (fun z => P.profile (P.across z) * b₁ z) P.step η₁
              fun l => pathSign D.model D.image *
                endSum (X + Y) a b c d D.numer D.plane (∫ t, P.profile t) l

/-- **The integral at the base point follows from the chart.** -/
theorem mirrorBaseValue (chart : MirrorEndChart) : MirrorBaseValue := by
  intro e G ψ φ a b c d X Y o p₀ hc hf hL s T hs hT haT
  obtain ⟨ε, hε, chart⟩ := chart e G ψ φ a b c d X Y o p₀ hc hf hL s T hs hT haT
  refine ⟨ε, hε, fun r D hbase hframe hsign hdir hshift hn hq hns hqs hev R₀ hR₀ => ?_⟩
  obtain ⟨ξ, m, S, S', χ, H, K, Ψ, ζ, ε', h, h1, h2⟩ := chart D.numer D.plane hn hq hns hqs hev
  rw [← hframe, ← hbase, ← hdir, ← hsign] at h
  rw [← hshift] at h1
  have ha : poleCoord D.sign ![a, 0, 0] = 0 := by
    rw [hsign]
    change (0 : ℝ) - -1 * 0 = 0
    ring
  have hqc : HasCompactSupport D.plane :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hqs.trans Metric.ball_subset_closedBall)
  obtain ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, g6⟩ := h.exists_baseValue h1 (Or.inr hsign) hn ha
    (hns.trans Metric.ball_subset_closedBall) hq.continuous hqc hR₀
  refine ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, fun P inner outer k1 k2 k3 k4 k5 k6 k7 k8 => ?_⟩
  obtain ⟨η₁, hη₁, value⟩ := g6 P inner outer k1 k2 k3 k4 k5 k6 k7 k8
  refine ⟨η₁, hη₁, value _ fun k hk => ?_⟩
  rw [mul_assoc, hframe, h2 _ k hk, endValue_eq _ _ _ _ _ _ _ _ (one_pos.trans_le hk).ne']
  rfl

/-- The density on the hyperplane of the pole has small support with the cutoff. -/
theorem tsupport_poleHalf {bc : Dir → ℝ} {a ε : ℝ}
    (h : tsupport bc ⊆ Metric.ball ![a, 0, 0] ε) :
    tsupport (poleHalf (-1) bc) ⊆ Metric.ball (a, 0) ε := by
  have hc : Continuous (polePlane (-1)) := by
    unfold polePlane
    fun_prop
  have h1 : tsupport (poleHalf (-1) bc) ⊆ polePlane (-1) ⁻¹' tsupport bc := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport bc).preimage hc)
    by_contra h2
    refine hp ?_
    have h3 : bc (polePlane (-1) p) = 0 := image_eq_zero_of_notMem_tsupport h2
    simp [poleHalf, h3]
  intro p hp
  have h2 := Metric.mem_ball.mp (h (h1 hp))
  have h3 := dist_le_pi_dist (polePlane (-1) p) ![a, 0, 0]
  exact Metric.mem_ball.mpr (max_lt ((h3 0).trans_lt h2) ((h3 1).trans_lt h2))

/-- **The integral at the base point for a chain with a wedge.** The frame of two mirrors has the
azimuths, the placement and the motion of the chain. -/
theorem WedgeEnd.baseValue (value : MirrorBaseValue) {r : ℕ} {W : WedgeEnd r} {L a b c d X Y : ℝ}
    {o : OrthonormalBasis (Fin 3) ℝ Point} (fits₀ : W.Fits L) (hc : MirrorConstants a b c d)
    (hf : MirrorFrame W.edge W.outAzimuth W.inAzimuth a b c d X Y o W.base W.turn) (hL : 0 < L)
    (hXY : X + Y = L) (h0 : W.frame 0 = o 0) (h1 : W.frame 1 = o 2) (h2 : W.frame 2 = o 1)
    (hsign : W.sign = -1) (hslope : W.slope = a) (hpar : pathSign W.model W.image = 1) {s : ℝ → ℝ}
    {T : ℝ} (hs : SmoothCosineBelow s T) (hT : T < 1) (haT : a ^ 2 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (bc : Dir → ℝ) (n : Dir → ℂ),
      tsupport bc ⊆ Metric.ball W.central ε → bc =ᶠ[𝓝 W.central] 1 →
      (∀ u, poleCoord W.sign u ≠ 0 → n u =
        twoDensity (Real.pi / W.opening) W.outAzimuth W.inAzimuth bc u *
          (poleCoord W.sign u : ℂ)) →
      (W.endLink s n (poleHalf W.sign bc)).Fits L → ∀ R₀ : ℝ, 0 < R₀ →
        ∃ (b₀ b₁ : Point → ℝ) (r₁ size : ℝ), IsAperture b₀ W.base R₀ ∧ IsAperture b₁ W.base R₀ ∧
          0 < r₁ ∧ 0 < size ∧ (∀ z ∈ Metric.ball W.base r₁, b₀ z = 1 ∧ b₁ z = 1) ∧
          ∀ (P : SectionProfile) (inner outer : ℝ), ContDiff ℝ ∞ P.step →
            ContDiff ℝ ∞ P.profile → HasCompactSupport P.profile → EndProfile P inner outer →
            outer < size → P.origin = W.base → P.frame 0 = W.frame 0 →
            (P.frame 1 = W.frame 1 ∨ P.frame 1 = -W.frame 1) →
            (∃ ℓ : ℝ, 0 < ℓ ∧ ℓ < size ∧ (∀ t ≤ -ℓ, P.step t = 0) ∧ ∀ t, ℓ ≤ t → P.step t = 1) →
            ∃ η₁ : ℝ, 0 < η₁ ∧ (W.endLink s n (poleHalf W.sign bc)).BaseValue b₀
              (fun z => P.profile (P.across z) * b₁ z) P.step η₁
                (endSum L a b c d n (poleHalf W.sign bc) (∫ t, P.profile t)) := by
  obtain ⟨ε, hε, value⟩ := value W.edge W.turn W.outAzimuth W.inAzimuth a b c d X Y o W.base hc hf
    (by rw [hXY]; exact hL) s T hs hT haT
  refine ⟨ε, hε, fun bc n hbs hb1 hnum fits R₀ hR₀ => ?_⟩
  have hn : ContDiff ℝ ∞ n := fits.numer_smooth
  rw [WedgeEnd.central, hslope] at hbs hb1
  have hnum' := hnum
  rw [hsign] at hnum'
  have hopt := fits₀.optical
  rw [hsign, neg_one_mul, sub_neg_eq_add] at hopt
  have hν : Real.pi / W.opening ≠ 0 := (div_pos Real.pi_pos fits₀.opening_mem.1).ne'
  obtain ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, g6⟩ := value r (W.endLink s n (poleHalf W.sign bc))
    rfl (eq_endFrame h0 h1 h2) hsign rfl rfl hn fits.plane_smooth
    ((tsupport_numer hn.continuous hnum').trans hbs)
    (by change tsupport (poleHalf W.sign bc) ⊆ _; rw [hsign]; exact tsupport_poleHalf hbs)
    (hc.numer_even hn.continuous hnum' hν fits₀.opening_sin hopt hb1) R₀ hR₀
  refine ⟨b₀, b₁, r₁, size, g1, g2, g3, g4, g5, fun P inner outer k1 k2 k3 k4 k5 k6 _ k7 k8 => ?_⟩
  obtain ⟨η₁, hη₁, h3⟩ := g6 P inner outer k1 k2 k3 k4 k5 k6 k7 k8
  refine ⟨η₁, hη₁, ?_⟩
  have h4 : (fun l => pathSign (W.endLink s n (poleHalf W.sign bc)).model
      (W.endLink s n (poleHalf W.sign bc)).image * endSum (X + Y) a b c d
        (W.endLink s n (poleHalf W.sign bc)).numer (W.endLink s n (poleHalf W.sign bc)).plane
          (∫ t, P.profile t) l) =
      endSum L a b c d n (poleHalf W.sign bc) (∫ t, P.profile t) := by
    funext l
    change pathSign W.model W.image * endSum (X + Y) a b c d n (poleHalf W.sign bc) _ l = _
    rw [hpar, one_mul, hXY]
  rwa [h4] at h3

/-- **The integral at the base point of an optical end section** follows from the common one. -/
theorem opticalBaseValue (value : MirrorBaseValue) : OpticalBaseValue := by
  intro v hv L hL R k l A e y x r W O η a b c d h s T hs hT haT
  obtain ⟨o, hf, h0, h1, h2⟩ := h.mirrorFrame
  rw [← h.edge] at hf
  obtain ⟨ε, hε, value⟩ := W.baseValue value h.fits h.constants hf hL (by ring) h0 h1 h2 h.sign
    h.slope h.parity hs hT haT
  exact ⟨ε, hε, fun bc n _ hbs hb1 hnum fits => value bc n hbs hb1 hnum fits⟩

end HearingTetrahedra.Wave.RowEvaluation
