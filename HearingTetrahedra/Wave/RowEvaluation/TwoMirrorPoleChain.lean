import HearingTetrahedra.Wave.LocalModel.LocalComparison
import HearingTetrahedra.Wave.WedgeKernel.TraceBoundRegular
import HearingTetrahedra.Wave.WedgeFrontPole.FrontPoleTheorem
import HearingTetrahedra.Wave.RowEvaluation.EndLinkTrace
import HearingTetrahedra.Wave.RowEvaluation.PoleWedge
import HearingTetrahedra.Wave.RowEvaluation.OrbitReads
import HearingTetrahedra.Wave.RowEvaluation.TwoMirrorRow
import HearingTetrahedra.Wave.PoleMoment.CircleValue

/-!
# The chain of a two-mirror orbit with an optical centre

When the centre of a two-mirror orbit is optical, the front of the active edge at the base point
has a simple pole. The data of the unfolded ray form the end of a band at the wedge, so the
chain of the orbit satisfies the conditions `EndLink.Fits`, and the trace near the orbit is the
value that the law of the total delay reads from the integral at the base point.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Dirichlet HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation HearingTetrahedra.Wave.LocalModel

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {r : ℕ}

/-- **The Dirichlet trace near a closed ray whose first front has a pole.** -/
theorem EndLink.Fits.orbitRead {D : EndLink r} (h : D.Fits L) (hv : AffineIndependent ℝ v)
    (comparison : LocalComparison) (regular : ModelsRegular) {W₀ : WaveModel} (hW₀ : W₀.Valid)
    {e₀ : Point ≃ᵃⁱ[ℝ] Point} (hfirst : D.first = W₀.modes e₀)
    (hm : HasLinkModels v (Fin.cons D.base D.center) (linkDelay D.firstDelay D.delay)
      (linkModels W₀ D.model) (linkPlaces e₀ D.place))
    {O : DirectedOrbit v L} (hbase : O.path 0 = D.base) (hdir : O.dir = D.frame 0)
    (hy : ∀ l, D.center l.castSucc = O.path (lateTime L D.delay l))
    (B : DirichletEigenbasis (tetrahedronInterior v)) {target : (ℝ → ℝ) → ℝ → ℂ}
    (value : PoleMoment.CircleValue D L target) :
    OrbitRead B O D.delay target := by
  obtain ⟨δ₀, hδ₀, value⟩ := value
  obtain ⟨m0, m1, m2⟩ := orbitMarks_facts O D.delay
  have hmarks : orbitMarks O D.delay = Fin.cons D.base D.center := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · exact m0.trans hbase
    · rw [Fin.succ_last, m2, hbase, ← h.returns]
      rfl
    · rw [m1, ← hy]
      rfl
  have hvalid (j) : (linkModels W₀ D.model j).Valid := by
    refine Fin.cases hW₀ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, Fin.cons_succ, Fin.snoc_last]
      trivial
    · simp only [linkModels, Fin.cons_succ, Fin.snoc_castSucc]
      have h1 := h.byImages j
      cases hj : D.model j with
      | free => trivial
      | image n => trivial
      | wedge β => rw [hj] at h1; exact h1.elim
      | edgeProduct β => rw [hj] at h1; exact h1.elim
  have hmodes : (fun j => (linkModels W₀ D.model j).modes (linkPlaces e₀ D.place j)) =
      D.modes := by
    funext j
    refine Fin.cases hfirst.symm (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · simp only [linkModels, linkPlaces, EndLink.modes, Fin.cons_succ, Fin.snoc_last]
    · simp only [linkModels, linkPlaces, EndLink.modes, Fin.cons_succ, Fin.snoc_castSucc]
  obtain ⟨R', hR', t₁, ht₁, piece⟩ := exists_link_piece h.first_pos h.delay_pos h.total hv
    comparison regular hvalid hm D.base (D.frame 0)
  rw [hmodes] at piece
  unfold OrbitRead
  rw [hmarks, hbase, hdir]
  refine ⟨δ₀, hδ₀, R', hR', fun R hR hRR => ?_⟩
  obtain ⟨c, hc, hcx, t, ht, chain⟩ := h.reads regular R hR
  obtain ⟨c₀, c₁, h0, h1, h0x, h1x, r₀, hr₀, value⟩ := value (min t R / 2)
    (half_pos (lt_min ht hR))
  have hsmall : min t R / 2 ≤ t ∧ min t R / 2 ≤ R :=
    ⟨(half_le_self (lt_min ht hR).le).trans (min_le_left _ _),
      (half_le_self (lt_min ht hR).le).trans (min_le_right _ _)⟩
  set cs : Fin (r + 3) → Point → ℝ := Fin.cons c₀ (Fin.snoc (α := fun _ => Point → ℝ) c c₁)
    with hcs
  have hap : ∀ j, IsAperture (cs j) ((Fin.cons D.base D.center : Fin (r + 3) → Point) j) R := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j)
    · exact h0.mono hsmall.2
    · simp only [hcs, Fin.cons_succ, Fin.snoc_last, h.returns]
      exact h1.mono hsmall.2
    · simp only [hcs, Fin.cons_succ, Fin.snoc_castSucc]
      exact hc j
  refine ⟨cs, hap, ?_, ?_, r₀, hr₀, fun r₁ hr₁ hr₁0 f hf => ?_⟩
  · intro j hj
    subst hj
    exact h0x
  · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => Fin.lastCases ?_ (fun j => ?_) j)
    · simp only [hcs, Fin.cons_succ, Fin.snoc_last, h.returns]
      exact h1x
    · simp only [hcs, Fin.cons_succ, Fin.snoc_castSucc]
      exact hcx j
  obtain ⟨η₁, Φ, hη₁, hΦ, hΦb, hvalue, hread⟩ := value r₁ hr₁ hr₁0 f hf
  obtain ⟨t', ht', trace⟩ := chain c₀ c₁ h0.1 h1.1
    (h0.2.2.1.trans (Metric.ball_subset_ball hsmall.1))
    (h1.2.2.1.trans (Metric.ball_subset_ball hsmall.1)) r₁ f hf η₁ Φ hη₁ hΦ hΦb hvalue
  refine ⟨min t₁ t', lt_min ht₁ ht', fun δ ε η hδ hε hη κ ρ g hl χ hχ => ?_⟩
  have le1 : min t₁ t' ≤ t' := min_le_right _ _
  have p := piece cs (fun j => (hap j).mono hRR) f hf.smooth δ ε η (hδ.trans (min_le_left _ _))
    (hε.trans (min_le_left _ _)) (hη.trans (min_le_left _ _)) κ ρ g hl B
  have q := trace δ ε η (hδ.trans le1) (hε.trans le1) (hη.trans le1) κ ρ g hl
  have s := hread ρ (contDiff_infty.mpr hl.window.smooth) hl.window.compact hl.window.near_one
    χ hχ
  refine (congrArg RapidDecay (funext fun k => ?_)).mp ((p.add q).add s)
  simp only [hcs]
  ring

end HearingTetrahedra.Wave.RowEvaluation
