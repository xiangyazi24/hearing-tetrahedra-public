import HearingTetrahedra.Wave.RowEvaluation.RetracedChain

/-!
# The trace of a retraced perpendicular

The apertures are chosen for the ray first, then the step function, then the laws of the delays.
For all sufficiently concentrated laws the trace of the chain is the circle integral of the row,
up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Laws of the delays: later delays near `a`, total delay near `L`, a short delay below `η`, and
the first moment in the short delay. -/
structure DelayLaws {q : ℕ} (a : Fin q → ℝ) (L δ ε η : ℝ) (κ : Fin q → ℝ → ℝ) (ρ : ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) : Prop where
  /-- The laws are smooth. -/
  smooth : ∀ j, ContDiff ℝ ∞ (κ j)
  /-- The laws are concentrated. -/
  support : ∀ j, tsupport (κ j) ⊆ Metric.closedBall (a j) δ
  /-- The laws have mass one. -/
  mass : ∀ j, ∫ s, κ j s = 1
  /-- The window of the total delay. -/
  window : WindowCutoff ρ L ε
  /-- The joint law is smooth. -/
  joint_smooth : ContDiff ℝ ∞ g
  /-- The joint law has compact support. -/
  joint_compact : HasCompactSupport g
  /-- The support of the joint law. -/
  joint_support : tsupport g ⊆ Ioo 0 η ×ˢ tsupport ρ
  /-- The first moment in the short delay. -/
  joint_moment : ∀ T, ∫ s, s * g (s, T) = T * ρ T

/-- The first moment of the joint law. -/
theorem DelayLaws.moment {q : ℕ} {a : Fin q → ℝ} {L δ ε η : ℝ} {κ : Fin q → ℝ → ℝ} {ρ : ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} (h : DelayLaws a L δ ε η κ ρ g) :
    lawMoment (fun z => (g z : ℂ)) = fun T => ((T * ρ T : ℝ) : ℂ) := by
  funext T
  rw [lawMoment, ← h.joint_moment T, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  push_cast
  rfl

/-- The complex values of a law: support and mass. -/
theorem DelayLaws.complex {q : ℕ} {a : Fin q → ℝ} {L δ ε η : ℝ} {κ : Fin q → ℝ → ℝ} {ρ : ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} (h : DelayLaws a L δ ε η κ ρ g) (j : Fin q) :
    tsupport (fun s => (κ j s : ℂ)) ⊆ Metric.closedBall (a j) δ ∧ ∫ s, (κ j s : ℂ) = 1 := by
  refine ⟨(closure_mono fun s hs => mem_support.mpr fun h' =>
    mem_support.mp hs (by simp [h'])).trans
    (h.support j), ?_⟩
  rw [integral_complex_ofReal, h.mass j, Complex.ofReal_one]

/-- The path of images consists of models treated by images. -/
theorem UnfoldsTo.byImages {P : ℝ → Point} : ∀ {r : ℕ} {W : Fin r → WaveModel}
    {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
    {x : Fin (r + 1) → Point} {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ},
      UnfoldsTo P r W e g a x G T → ∀ j, (W j).ByImages
  | 0, _, _, _, _, _, _, _, _, j => j.elim0
  | _ + 1, _, _, _, _, _, _, _, h, j =>
    Fin.cases h.2.1 (fun j => UnfoldsTo.byImages h.2.2.2.2.2.2 j) j

/-- The delays of an unfolded path are positive. -/
theorem UnfoldsTo.delay_pos {P : ℝ → Point} : ∀ {r : ℕ} {W : Fin r → WaveModel}
    {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
    {x : Fin (r + 1) → Point} {G : Point ≃ᵃⁱ[ℝ] Point} {T : ℝ},
      UnfoldsTo P r W e g a x G T → ∀ j, 0 < a j
  | 0, _, _, _, _, _, _, _, _, j => j.elim0
  | _ + 1, _, _, _, _, _, _, _, h, j =>
    Fin.cases h.2.2.1 (fun j => UnfoldsTo.delay_pos h.2.2.2.2.2.2 j) j

namespace RetracedRay

variable {r : ℕ} {D : RetracedRay r} {row : Row} {L : ℝ}

/-- The models of all gaps of the chain. -/
def models (D : RetracedRay r) (row : Row) : Fin (r + 3) → WaveModel :=
  Fin.cons (.wedge row.key.angle) (Fin.snoc (α := fun _ => WaveModel) D.model .free)

/-- The placements of all gaps of the chain. -/
def places (D : RetracedRay r) : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point :=
  Fin.cons D.edge (Fin.snoc (α := fun _ => Point ≃ᵃⁱ[ℝ] Point) D.place
    (AffineIsometryEquiv.refl ℝ Point))

/-- The openings of all models are admissible. -/
theorem models_valid (hmodel : ∀ j, (D.model j).ByImages) (j : Fin (r + 3)) :
    (D.models row j).Valid := by
  refine Fin.cases ⟨row.key.anglePos, row.key.angleLt⟩ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · simp only [models, Fin.cons_succ, Fin.snoc_last]
    trivial
  · simp only [models, Fin.cons_succ, Fin.snoc_castSucc]
    have h := hmodel j
    cases hj : D.model j with
    | free => trivial
    | image n => trivial
    | wedge β => rw [hj] at h; exact h.elim
    | edgeProduct β => rw [hj] at h; exact h.elim

/-- The trace of the chain with fixed apertures and a fixed step function. The hypotheses are the
front of the edge, the transport along the path, and the integral at the base point. -/
theorem Fits.rapidDecay_chain (h : D.Fits row L) (regular : ModelsRegular) {δ₀ : ℝ}
    (hlimit : ∀ (e G : Point ≃ᵃⁱ[ℝ] Point) (X : ℝ)
      (o : OrthonormalBasis (Fin 3) ℝ Point) (p₀ : Point),
      RayFrame e D.azimuth row.key.skew D.cosine X o p₀ →
      IsHalfTurn e D.azimuth row.key.skew D.cosine L G → ∀ s, SmoothCosine s → ∀ b : Dir → ℝ,
        ContDiff ℝ ∞ b → b =ᶠ[𝓝 0] 1 → ∀ β : ℝ → ℂ, ContDiff ℝ ∞ β →
          tsupport β ⊆ Metric.ball 0 δ₀ → β =ᶠ[𝓝 0] 1 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
            ρ =ᶠ[𝓝 L] 1 → ∀ γ : ℝ → ℂ, (∀ T, γ T = ((T * ρ T : ℝ) : ℂ)) → ∀ χ : ℝ → ℝ,
              CircleCutoff χ δ₀ → RapidDecay fun k => 1 / (2 * Real.pi) * (∫ u : ℝ,
                wave k (closedLength s row.key.skew D.cosine X L (0, u)) *
                  (γ (closedLength s row.key.skew D.cosine X L (0, u)) * closedAmplitude (o 0)
                    (pullDir G (edgeDir e s D.azimuth)) row.key.skew D.cosine
                      (edgeDensity row.key.nu D.azimuth b) β u)) - rowCircle χ L row k)
    {s : ℝ → ℝ} (hs : SmoothCosine s) {b : Dir → ℝ} (hb : ContDiff ℝ ∞ b) (hb1 : b =ᶠ[𝓝 0] 1)
    (hq : ContDiff ℝ ∞ (edgeDensity row.key.nu D.azimuth b)) {ρ₂ : ℝ}
    (hqs : tsupport (edgeDensity row.key.nu D.azimuth b) ⊆ Metric.closedBall 0 ρ₂)
    {ρ₁ : ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁) {δ₁ δ₂ : ℝ}
    (hfront : HasFront ((WaveModel.wedge row.key.angle).modes D.edge) (fun t => (ρ₁ t : ℂ))
      (edgeKernel (edgeDir D.edge s D.azimuth) (edgeShift D.edge s D.azimuth)
        (edgeDensity row.key.nu D.azimuth b)) (D.center 0) D.base δ₁)
    {c : Fin (r + 3) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j))
    (hs₁ : tsupport (c (0 : Fin (r + 2)).succ) ⊆ Metric.ball (D.center 0) δ₁)
    (hs₀ : tsupport (c 0) ⊆ Metric.ball D.base δ₁)
    (hpath : PassesPath D.model D.place D.image D.delay D.base D.base (edgeDir D.edge s D.azimuth)
      (edgeShift D.edge s D.azimuth) (Metric.closedBall 0 ρ₂) (fun j => c j.castSucc.succ) δ₂)
    (hs₀' : ∀ y, c 0 y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hs₂ : ∀ y, c (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hchamber : ∀ y, c (0 : Fin (r + 2)).succ y ≠ 0 → D.place 0 y ∈ (D.model 0).images.chamber)
    {f : ℝ → ℝ} {r₁ : ℝ} (hf : StepFunction r₁ f) {β : ℝ → ℂ} (hβ : ContDiff ℝ ∞ β)
    (hβs : tsupport β ⊆ Metric.ball 0 δ₀) (hβ1 : β =ᶠ[𝓝 0] 1) {κ₁ : ℝ → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁ ∧ HasCompactSupport κ₁) {η₁ : ℝ} (hη₁ : tsupport κ₁ ⊆ Icc (-η₁) η₁)
    (hbase : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η₁) η₁ → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral (AffineIsometryEquiv.refl ℝ Point) (c 0)
          (fun y => (c (Fin.last (r + 2)) y : ℂ)) f D.base (D.frame 0) κ k
          (fun x => dirWave (pullDir D.turn (edgeDir D.edge s D.azimuth))
            (pullShift D.turn (edgeDir D.edge s D.azimuth) (edgeShift D.edge s D.azimuth))
              (edgeDensity row.key.nu D.azimuth b) k x.1 x.2) -
            ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) * ∫ u : ℝ,
              wave k (closedLength s row.key.skew D.cosine D.start L (0, u)) *
                closedAmplitude (D.frame 0) (pullDir D.turn (edgeDir D.edge s D.azimuth))
                  row.key.skew D.cosine (edgeDensity row.key.nu D.azimuth b) β u)‖ ≤
                    C / k ^ N * ∫ s, ‖κ s‖)
    {t₁ t₂ : ℝ} (h1 : ∀ s, |s - (D.reach + D.start)| ≤ t₁ → ρ₁ s = 1)
    (h2 : ∀ s, |s - 0| ≤ t₂ → κ₁ s = 1) {δ ε η : ℝ} (hδ : (r + 1) * δ ≤ t₁ / 3)
    (hδ' : δ ≤ δ₂) (hε : ε ≤ t₁ / 3) (hη : η ≤ t₁ / 3) (hη' : η ≤ t₂)
    {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hlaws : DelayLaws D.delay L δ ε η κ ρ g) {χ : ℝ → ℝ} (hχ : CircleCutoff χ δ₀) :
    RapidDecay fun k => chainTrace (fun j => (D.models row j).modes (D.places j))
      (fun z => ((D.chainWeight c κ g f z : ℝ) : ℂ)) k - rowCircle χ L row k := by
  have hmodel := UnfoldsTo.byImages h.unfolds
  let E := D.chain row c ρ₁ κ₁ κ g f
  obtain ⟨l0, l1, l2⟩ := chain_law (D := D) (row := row) c ρ₁ κ₁ κ g f
  have hE : E.Admissible := admissible_chain hmodel hc hρ₁ hκ₁ (fun j => ⟨hlaws.smooth j,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hlaws.support j)⟩)
    hlaws.joint_smooth hlaws.joint_compact hf hchamber
  have hreg (j) : (E.modes j).Regular := regular _ (D.models_valid (row := row) hmodel j) _
  obtain ⟨e1, e2⟩ := contDiff_edge D.edge hs D.azimuth
  have hqc : HasCompactSupport (edgeDensity row.key.nu D.azimuth b) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hqs
  have hlw (j : Fin (r + 1)) : E.lw j.castSucc.succ = fun s => (κ j s : ℂ) := by
    funext s
    rw [ChainData.lw, l1]
  have hturn (y) : pathMotion (r + 1) E.model E.place D.image y = D.turn y :=
    (motionFrom_last (r + 1) (AffineIsometryEquiv.refl ℝ Point) D.model D.place D.image y).symm
  have hmain := hE.exists_main hreg e1 e2 hq hqc hqs (y₀ := D.center 0) (δ := δ₁) hfront hs₁ hs₀
    (g := D.image) (a := D.delay) (δ' := δ₂) hpath (G := D.turn) hturn hs₀' hs₂
    (fun j => by
      rw [hlw]
      exact (hlaws.complex j).1.trans (Metric.closedBall_subset_closedBall hδ'))
    (fun j => by
      rw [hlw]
      exact (hlaws.complex j).2)
    (fun s S hg => by
      rw [l2]
      have h3 := (hlaws.joint_support (subset_tsupport g hg)).1
      refine h2 s ?_
      rw [sub_zero, abs_of_pos h3.1]
      exact h3.2.le.trans hη')
    (η := η₁) (by rwa [l2]) hbase
  have hsign : pathSign E.model D.image = 1 := h.sign
  simp only [hsign, one_mul] at hmain
  have hch : ContDiff ℝ ∞ fun u : ℝ => ((0 : Plane), u) := contDiff_const.prodMk contDiff_id
  have hχ' : ContDiff ℝ ∞ fun u : ℝ => sectionChart row.key.skew D.cosine (0, u) :=
    ((contDiff_sectionChart row.key.skew D.cosine).of_le (by simp)).comp hch
  have hℓ : Continuous fun u : ℝ => closedLength s row.key.skew D.cosine D.start L (0, u) :=
    ((contDiff_closed hs row.key.skew D.cosine D.start L).1.comp hch).continuous
  let A : ℝ → ℂ := closedAmplitude (D.frame 0) (pullDir D.turn (edgeDir D.edge s D.azimuth))
    row.key.skew D.cosine (edgeDensity row.key.nu D.azimuth b) β
  have hA : Continuous A := by
    refine (hβ.continuous.mul (continuous_const.mul (hq.comp hχ').continuous)).mul
      (Complex.continuous_ofReal.comp ?_)
    exact (((contDiff_pullDir D.turn e1).comp hχ').continuous).inner continuous_const
  have hAc : HasCompactSupport A := by
    have hβc : HasCompactSupport β := (isCompact_closedBall (0 : ℝ) δ₀).of_isClosed_subset
      (isClosed_tsupport _) (hβs.trans Metric.ball_subset_closedBall)
    exact hβc.mul_right.mul_right
  have hρs : ContDiff ℝ ∞ ρ := contDiff_infty.mpr hlaws.window.smooth
  have hjt : lawMoment E.jt = fun T => ((T * ρ T : ℝ) : ℂ) := hlaws.moment
  have hγ : ContDiff ℝ ∞ (lawMoment E.jt) := by
    rw [hjt]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_id.mul hρs)
  have hγc : HasCompactSupport (lawMoment E.jt) := by
    rw [hjt]
    exact (hlaws.window.compact.mul_left (f := fun T => T)).comp_left (g := Complex.ofReal) rfl
  have h3 := hE.rapidDecay hreg hℓ hA hAc hγ hγc hmain
  have h4 := hlimit D.edge D.turn D.start D.frame D.base h.frame h.turn s hs b hb hb1 β hβ hβs hβ1
    ρ hρs hlaws.window.near_one (lawMoment E.jt) (fun T => congrFun hjt T) χ hχ
  have h5 : (fun z : MarkedPoint (r + 2) => ((D.chainWeight c κ g f z : ℝ) : ℂ)) = fun z =>
      E.weight z.1 * (E.jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) * ∏ j, E.lw j (z.2 j)) :=
    funext fun z => chainWeight_eq c (fun s hg hκ => h.cutoffs_one h1 h2 hδ hε hη hη'
      hlaws.support hlaws.window hlaws.joint_support s hg hκ) z
  rw [h5]
  have h6 := h3.add h4
  convert h6 using 2
  exact (sub_add_sub_cancel _ _ _).symm

end RetracedRay

end HearingTetrahedra.Wave.RowEvaluation
