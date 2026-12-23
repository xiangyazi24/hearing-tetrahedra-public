import HearingTetrahedra.Wave.RowEvaluation.SectionLinkTrace
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.PlanarLinkFolding
import HearingTetrahedra.Wave.RowEvaluation.PlanarSection
import HearingTetrahedra.Wave.RowEvaluation.PlanarAltitudeSectionReads

/-!
# The read of one direction of a ray in a face

The chain of the odd first gap and the doubled later gaps reads the circle integral of the row.
The chain of the true local models is half of it, and the Dirichlet trace is the chain of the
true local models. So one direction of the ray reads the directed planar section.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

variable {r : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- The reflection in the face of a ray, seen by a chain: an involution exchanging the two sides
of the face, fixing the places of all marks and the direction at the base point. -/
structure FaceSymmetry (D : SectionLink r) (S : Point ≃ᵃⁱ[ℝ] Point) (H : Set Point) : Prop where
  /-- The reflection is an involution. -/
  involutive : ∀ x, S (S x) = x
  /-- The chamber side is measurable. -/
  measurable : MeasurableSet H
  /-- The reflection exchanges the two sides of the face. -/
  side : ∀ᵐ y : Point, S y ∈ H ↔ y ∉ H
  /-- The marks lie in the face. -/
  marks : ∀ j, S (D.markCenter j) = D.markCenter j
  /-- The direction at the base point lies in the face. -/
  direction : S.linearIsometryEquiv (D.frame 0) = D.frame 0
  /-- The modes of the first gap are odd. -/
  odd : ∀ a x, D.first.mode a (S x) = -D.first.mode a x

/-- The true local models of a chain along a ray in a face: the first gap is the odd first gap
cut to the chamber side, and every later gap is the normalized odd part of the doubled gap cut to
the chamber side. -/
structure HalfModels (F : Fin (r + 3) → GapModes) (S : Point ≃ᵃⁱ[ℝ] Point) (H : Set Point)
    (W : Fin (r + 3) → WaveModel) (e : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The later modes have a symmetry of the indices that acts as the reflection. -/
  symmetry : ∀ j : Fin (r + 3), j ≠ 0 → ∃ σ : ModeIndex ≃ᵐ ModeIndex,
    MeasurePreserving σ (F j).measure (F j).measure ∧
      (∀ a, (F j).frequency (σ a) = (F j).frequency a) ∧
        ∀ a x, (F j).mode (σ a) x = (F j).mode a (S x)
  /-- The true modes have the spectral measure of the doubled modes. -/
  measure : ∀ j, ((W j).modes (e j)).measure = (F j).measure
  /-- The true modes have the frequencies of the doubled modes. -/
  frequency : ∀ j, ((W j).modes (e j)).frequency = (F j).frequency
  /-- The first gap. -/
  first : ∀ a x, ((W 0).modes (e 0)).mode a x = H.indicator ((F 0).mode a) x
  /-- The later gaps. -/
  later : ∀ j : Fin (r + 3), j ≠ 0 → ∀ a x, ((W j).modes (e j)).mode a x = H.indicator
    (fun y => ((Real.sqrt 2)⁻¹ : ℂ) * ((F j).mode a y - (F j).mode a (S y))) x

/-- The weight of a chain with admissible data is a joint test. -/
private theorem jointTest_linkWeight {a₀ : ℝ} {a : Fin (r + 1) → ℝ}
    (htotal : a₀ + ∑ j, a j = L) {p d : Point} {c : Fin (r + 3) → Point → ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {δ ε η : ℝ} {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hl : DelayLaws a L δ ε η κ ρ g) :
    JointTest fun z => ((linkWeight p d c κ g f z : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ ∞ (linkWeight p d c κ g f) :=
    contDiff_linkWeight (fun j => (hc j).1) hl.smooth hl.joint_smooth hf
  have h2 : HasCompactSupport (linkWeight p d c κ g f) := by
    let t := max (max δ ε) (max η 0)
    have hK : IsCompact ((univ.pi fun j => tsupport (c j)) ×ˢ (univ.pi fun j =>
        Metric.closedBall (linkDelay a₀ a j) ((r + 3) * t))) :=
      (isCompact_univ_pi fun j => (hc j).2).prod
        (isCompact_univ_pi fun j => isCompact_closedBall _ _)
    refine hK.of_isClosed_subset (isClosed_tsupport _) fun z hz => ⟨fun j _ =>
      (mem_tsupport_linkWeight hz).2.2 j, fun j _ => ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (linkDelay_near htotal ((le_max_left δ ε).trans (le_max_left _ _))
      ((le_max_right δ ε).trans (le_max_left _ _))
      ((le_max_left η 0).trans (le_max_right _ _))
      ((le_max_right η 0).trans (le_max_right _ _)) hl (mem_tsupport_linkWeight hz).1
      (mem_tsupport_linkWeight hz).2.1).2 j
  exact ⟨Complex.ofRealCLM.contDiff.comp h1, h2.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

/-- **The trace of one direction of a ray in a face** is half of the value of the doubled chain. -/
theorem SectionLink.Fits.linkRead_face {D : SectionLink r} {target : (ℝ → ℝ) → ℝ → ℂ}
    (h : D.Fits L target) (hv : AffineIndependent ℝ v) (comparison : LocalComparison)
    (regular : ModelsRegular) {S : Point ≃ᵃⁱ[ℝ] Point} {H : Set Point}
    (face : FaceSymmetry D S H) {F : Fin (r + 3) → GapModes} (hF0 : F 0 = D.first)
    (hreg : ∀ j, (F j).Regular) (htrace : ∀ w k, chainTrace F w k = chainTrace D.modes w k)
    {W : Fin (r + 3) → WaveModel} (hW : ∀ j, (W j).Valid)
    {e : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point}
    (hm : HasLinkModels v D.markCenter (linkDelay D.firstDelay D.delay) W e)
    (half : HalfModels F S H W e) (B : DirichletEigenbasis (tetrahedronInterior v)) :
    LinkRead D.markCenter (D.frame 0) D.delay L
      (fun c κ g f => dirichletTrace B (linkWeight D.base (D.frame 0) c κ g f))
      (fun χ k => (1 / 2 : ℂ) * target χ k) := by
  refine (h.linkRead regular).transfer_mul (1 / 2) ?_
  obtain ⟨R', hR', t, ht, piece⟩ := exists_link_piece h.first_pos h.delay_pos h.total hv
    comparison regular hW hm D.base (D.frame 0)
  have sym (j : Fin (r + 3)) : ∃ σ : ModeIndex ≃ᵐ ModeIndex, j ≠ 0 →
      MeasurePreserving σ (F j).measure (F j).measure ∧
        (∀ a, (F j).frequency (σ a) = (F j).frequency a) ∧
          ∀ a x, (F j).mode (σ a) x = (F j).mode a (S x) := by
    by_cases hj : j = 0
    · exact ⟨MeasurableEquiv.refl _, fun h => (h hj).elim⟩
    · obtain ⟨σ, hσ⟩ := half.symmetry j hj
      exact ⟨σ, fun _ => hσ⟩
  choose σ hσ using sym
  refine ⟨R', hR', t, ht, fun c hc hc0 hcj f r₁ hf δ ε η hδ hε hη κ ρ g hl => ?_⟩
  have hw := jointTest_linkWeight h.total (p := D.base) (d := D.frame 0) (c := c)
    (fun j => ⟨(hc j).1, (hc j).2.1⟩) hf.smooth hl
  have hbase : S D.base = D.base := face.marks 0
  have hinner (y : Point) : ⟪S y - D.base, D.frame 0⟫ = ⟪y - D.base, D.frame 0⟫ := by
    have h1 : S y - D.base = S.linearIsometryEquiv (y - D.base) := by
      have h2 := S.map_vsub y D.base
      rw [vsub_eq_sub, vsub_eq_sub, hbase] at h2
      exact h2.symm
    conv_lhs => rw [h1, ← face.direction]
    rw [S.linearIsometryEquiv.inner_map_map]
  have hinv (i : Fin (r + 3)) (x : Fin (r + 3) → Point) (s : Fin (r + 3) → ℝ) :
      ((linkWeight D.base (D.frame 0) c κ g f (update x i (S (x i)), s) : ℝ) : ℂ) =
        (linkWeight D.base (D.frame 0) c κ g f (x, s) : ℂ) := by
    have hap (j : Fin (r + 3)) : c j (update x i (S (x i)) j) = c j (x j) := by
      rcases eq_or_ne j i with rfl | hji
      · rw [update_self]
        rcases eq_or_ne j 0 with hj | hj
        · exact hc0 j hj S (face.marks j) face.direction _
        · exact hcj j hj (D.frame 0) S (face.marks j) face.direction _
      · rw [update_of_ne hji]
    have hht (j : Fin (r + 3)) : f ⟪update x i (S (x i)) j - D.base, D.frame 0⟫ =
        f ⟪x j - D.base, D.frame 0⟫ := by
      rcases eq_or_ne j i with rfl | hji
      · rw [update_self, hinner]
      · rw [update_of_ne hji]
    simp only [linkWeight, hap, hht]
  have hodd : ∀ a x, (F 0).mode a (S x) = -(F 0).mode a x := by
    rw [hF0]
    exact face.odd
  have fold (k : ℝ) := chainTrace_fold (F := F) (T := fun j => (W j).modes (e j)) hreg
    face.involutive face.measurable face.side hodd σ (fun j hj => (hσ j hj).1)
      (fun j hj => (hσ j hj).2.1) (fun j hj => (hσ j hj).2.2) half.measure half.frequency
        half.first half.later hw hinv k
  have h1 := piece c hc f hf.smooth δ ε η hδ hε hη κ ρ g hl B
  refine (congrArg RapidDecay (funext fun k => ?_)).mp h1
  rw [fold k, htrace]

/-- **The read of one direction of a planar ray.** -/
theorem SectionLink.Fits.orbitRead_face {D : SectionLink r} {row : Row} (hp : PlanarRow row)
    (h : D.Fits L fun χ k => rowCircle χ L row k) (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) {S : Point ≃ᵃⁱ[ℝ] Point}
    {H : Set Point} (face : FaceSymmetry D S H) {F : Fin (r + 3) → GapModes}
    (hF0 : F 0 = D.first) (hreg : ∀ j, (F j).Regular)
    (htrace : ∀ w k, chainTrace F w k = chainTrace D.modes w k) {W : Fin (r + 3) → WaveModel}
    (hW : ∀ j, (W j).Valid) {e : Fin (r + 3) → Point ≃ᵃⁱ[ℝ] Point}
    (hm : HasLinkModels v D.markCenter (linkDelay D.firstDelay D.delay) W e)
    (half : HalfModels F S H W e) {O : DirectedOrbit v L} (hbase : O.path 0 = D.base)
    (hdir : O.dir = D.frame 0) (hy : ∀ l, D.center l.castSucc = O.path (lateTime L D.delay l))
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    OrbitRead B O D.delay (planarDirectedSection row L) := by
  have h1 := h.linkRead_face hv comparison regular face hF0 hreg htrace hW hm half B
  have htarget : (fun χ k => (1 / 2 : ℂ) * rowCircle χ L row k) = planarDirectedSection row L := by
    funext χ k
    exact (planarDirectedSection_eq_half_rowCircle hp L χ k).symm
  rw [htarget] at h1
  obtain ⟨m0, m1, m2⟩ := orbitMarks_facts O D.delay
  have hmarks : orbitMarks O D.delay = D.markCenter := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · exact m0.trans hbase
    · rw [Fin.succ_last, m2, hbase, ← h.returns]
      rfl
    · rw [m1, ← hy]
      rfl
  unfold OrbitRead
  rw [hmarks, hbase, hdir]
  exact h1

end HearingTetrahedra.Wave.RowEvaluation
