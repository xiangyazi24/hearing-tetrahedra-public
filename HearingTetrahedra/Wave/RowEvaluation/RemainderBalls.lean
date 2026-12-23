import HearingTetrahedra.Wave.ImageEvaluation.GroupGap
import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.WedgeKernel.TraceBoundRegular
import HearingTetrahedra.Wave.RowEvaluation.BandMarks
import HearingTetrahedra.Wave.RowEvaluation.RemainderModels

/-!
# Balls with a finite group of images

A ball of this kind is all that the partition of a band uses: the tetrahedron is the placed
chamber of a finite group of images in the ball, the motions of the group are the products of
the mirrors of the faces through the centre, and waves that stay in the ball are those of the
chamber. The image models at points away from the vertices and the active edges are examples. A
compact family of rays whose points have such balls has balls of one common size.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ}

/-- The ball of radius `R` about `p` is a ball of the group of images `I`, placed by `e`. -/
structure GroupBall (v : Fin 4 → Point) (p : Point) (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup)
    (e : Point ≃ᵃⁱ[ℝ] Point) : Prop where
  /-- The group has a chamber. -/
  chamber : ∃ U : TopologicalSpace.Opens Point, IsChamber I U
  /-- The sign of an element is its determinant. -/
  sign_det : ∀ g : I.Element,
    (((I.sign g : ℤˣ) : ℤ) : ℝ) = LinearMap.det (I.action g).toLinearEquiv.toLinearMap
  /-- The centre lies on the faces in `J`. -/
  centre : ∀ k ∈ J, bary v k p = 0
  /-- The other faces stay away. -/
  clear : ∀ k ∉ J, ∀ x ∈ Metric.ball p R, 0 < bary v k x
  /-- The tetrahedron is the placed chamber in the ball. -/
  agree : (tetrahedronInterior v : Set Point) ∩ Metric.ball p R =
    (e ⁻¹' I.chamber) ∩ Metric.ball p R
  /-- The motions of the group are the products of the mirrors. -/
  motions : ∀ M : Point ≃ᵃⁱ[ℝ] Point, M ∈ contactGroup v J ↔ ∃ g, imageMotion I e g = M
  /-- The modes of the group are regular. -/
  regular : (placedGap I e).Regular
  /-- Waves that stay in the ball are those of the placed chamber. -/
  compare : ∀ (B : DirichletEigenbasis (tetrahedronInterior v)) (C : Set Point), IsCompact C →
    ∀ r : ℝ, 0 ≤ r → Metric.cthickening r C ⊆ Metric.ball p R →
      SameWaves (eigenGap B) (placedGap I e) C r

/-- A smaller ball about the same centre has the same group. -/
theorem GroupBall.restrict {p : Point} {R r : ℝ} {J : Finset (Fin 4)} {I : ImageGroup}
    {e : Point ≃ᵃⁱ[ℝ] Point} (h : GroupBall v p R J I e) (hr : r ≤ R) :
    GroupBall v p r J I e := by
  have hsub : Metric.ball p r ⊆ Metric.ball p R := Metric.ball_subset_ball hr
  refine ⟨h.chamber, h.sign_det, h.centre, fun k hk x hx => h.clear k hk x (hsub hx), ?_,
    h.motions, h.regular, fun B C hC s hs hCs => h.compare B C hC s hs (hCs.trans hsub)⟩
  have h1 := congrArg (· ∩ Metric.ball p r) h.agree
  simpa only [inter_assoc, inter_eq_self_of_subset_right hsub] using h1

/-- The modes of a placed model treated by images are the placed modes of its group. -/
theorem modes_eq_placedGap {M : WaveModel} (hM : M.ByImages) (e : Point ≃ᵃⁱ[ℝ] Point) :
    M.modes e = placedGap M.images e := by
  have h1 : M.baseMeasure = planeMeasure ∧ M.baseFrequency = planeFrequency := by
    cases M with
    | free => exact ⟨rfl, rfl⟩
    | image n => exact ⟨rfl, rfl⟩
    | wedge β => exact hM.elim
    | edgeProduct β => exact hM.elim
  have h2 : (fun a x => M.baseMode a (e x)) = fun a x => groupMode M.images a.1 (e x) := by
    funext a x
    rw [baseMode_eq_groupMode hM]
  obtain ⟨hμ, hf⟩ := h1
  unfold WaveModel.modes placedGap
  congr 1

/-- An image model at a point is a ball of its group. -/
theorem ImageBall.toGroupBall (hv : AffineIndependent ℝ v) {p : Point} {R : ℝ}
    {J : Finset (Fin 4)} {W : WaveModel} {e : Point ≃ᵃⁱ[ℝ] Point} (h : ImageBall v p R J W e) :
    GroupBall v p R J W.images e := by
  have hchamber : W.images.chamber = W.domain := by
    have hW := h.byImages
    cases W with
    | free => rfl
    | image n => rfl
    | wedge β => exact hW.elim
    | edgeProduct β => exact hW.elim
  have hmodes := modes_eq_placedGap h.byImages e
  obtain ⟨U, _, hU⟩ := exists_modelChamber h.byImages
  refine ⟨⟨U, hU⟩, images_sign_eq_det h.byImages, h.centre, h.clear, ?_, h.motions, ?_,
    fun B C hC s hs hCs => ?_⟩
  · rw [hchamber]
    exact h.agree
  · rw [← hmodes]
    exact modelsRegular_of_wedge LocalModel.wedgeModesRegular W h.valid e
  · rw [← hmodes]
    exact LocalModel.localComparison v hv B W h.valid e _ Metric.isOpen_ball h.agree C hC s hs hCs

/-- Every point of the tetrahedron that is not a vertex and not on an active edge has a ball of
images. -/
theorem exists_groupBall (hv : AffineIndependent ℝ v) {p : Point} (hp : Inside v p)
    (hcard : (contactFaces v p).card ≤ 2) (hact : ¬ ActiveContact v p) :
    ∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
      0 < R ∧ GroupBall v p R J I e := by
  obtain ⟨R, J, W, e, hR, h⟩ := exists_imageBall hv hp hcard hact
  exact ⟨R, J, W.images, e, hR, h.toGroupBall hv⟩

/-- **One radius for the whole family.** If all points of a compact family of periodic rays have
balls of images, then there is one radius `h` such that the ball of radius `h` about any point of
the family lies well inside such a ball. The radii of these balls can be bounded by any given
number. -/
theorem exists_uniform_groupBall (hL : 0 < L) {K : Set Path} (hK : IsCompact K)
    (hrays : K ⊆ rays v L)
    (hballs : ∀ y ∈ K, ∀ t, ∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup)
      (e : Point ≃ᵃⁱ[ℝ] Point), 0 < R ∧ GroupBall v (y t) R J I e)
    {d : ℝ} (hd : 0 < d) :
    ∃ h : ℝ, 0 < h ∧ ∀ y ∈ K, ∀ t : ℝ,
      ∃ (p : Point) (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup) (e : Point ≃ᵃⁱ[ℝ] Point),
        GroupBall v p R J I e ∧ (∃ y' ∈ K, ∃ t', p = y' t') ∧ R ≤ d ∧ 2 * h ≤ R ∧
          Metric.ball (y t) h ⊆ Metric.ball p (R / 2) := by
  set S : Set Point := (fun q : Path × ℝ => q.1 q.2) '' (K ×ˢ Icc 0 L) with hS
  have hSc : IsCompact S := (hK.prod isCompact_Icc).image continuous_eval
  have hmem : ∀ y ∈ K, ∀ t : ℝ, y t ∈ S := by
    intro y hy t
    obtain ⟨s, hs, he⟩ := (PeriodicRay.periodic (hrays hy)).exists_mem_Ico₀ hL t
    exact ⟨(y, s), ⟨hy, hs.1, hs.2.le⟩, he.symm⟩
  have hpt : ∀ p : S, ∃ (R : ℝ) (J : Finset (Fin 4)) (I : ImageGroup)
      (e : Point ≃ᵃⁱ[ℝ] Point), 0 < R ∧ GroupBall v p R J I e := by
    rintro ⟨p, ⟨y, t⟩, ⟨hy, _⟩, rfl⟩
    exact hballs y hy t
  choose R₀ J I e hR₀ hball₀ using hpt
  set R : S → ℝ := fun p => min (R₀ p) d with hRdef
  have hR (p : S) : 0 < R p := lt_min (hR₀ p) hd
  have hball (p : S) : GroupBall v p (R p) (J p) (I p) (e p) :=
    (hball₀ p).restrict (min_le_left _ _)
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun y hy t => absurd (hmem y hy t) (by simp [h0])⟩
  obtain ⟨F, hF⟩ := hSc.elim_finite_subcover
    (fun p : S => Metric.ball (p : Point) (R p / 2)) (fun _ => Metric.isOpen_ball)
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hR _))⟩)
  obtain ⟨p₀, hp₀⟩ := hne
  have hFne : F.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hF hp₀)
    exact ⟨p, hp⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hSc
    (c := fun p : F => Metric.ball ((p : S) : Point) (R p / 2)) (fun _ => Metric.isOpen_ball)
    (fun q hq => by
      obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.mp (hF hq)
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hq'⟩)
  set r : ℝ := F.inf' hFne (fun p => R p / 2) with hr
  have hr0 : 0 < r := (Finset.lt_inf'_iff _).mpr fun p _ => half_pos (hR p)
  refine ⟨min δ (r / 2), lt_min hδ (half_pos hr0), fun y hy t => ?_⟩
  obtain ⟨⟨p, hpF⟩, hp⟩ := hleb _ (hmem y hy t)
  have hrp : r ≤ R p / 2 := Finset.inf'_le (fun p => R p / 2) hpF
  have hpos : ∃ y' ∈ K, ∃ t', ((p : S) : Point) = y' t' := by
    obtain ⟨⟨y', t'⟩, ⟨hy', _⟩, he⟩ := p.2
    exact ⟨y', hy', t', he.symm⟩
  refine ⟨p, R p, J p, I p, e p, hball p, hpos, min_le_right _ _, ?_,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hp⟩
  have := min_le_right δ (r / 2)
  linarith [hR p]

end HearingTetrahedra.Wave.RowEvaluation
