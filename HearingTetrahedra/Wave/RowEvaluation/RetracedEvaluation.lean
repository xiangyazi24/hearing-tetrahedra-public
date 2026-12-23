import HearingTetrahedra.Wave.OrbitCover.RetracedCover
import HearingTetrahedra.Wave.RowEvaluation.RetracedCarrier
import HearingTetrahedra.Wave.RowEvaluation.RetracedGeometry

/-!
# Evaluation of the carriers of retraced perpendiculars

The normal form reduces the trace near the carrier to a chain with one gap across the active
edge. The chain gives the circle integral of the row, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity HearingTetrahedra.Dirichlet
open HearingTetrahedra.FirstActive
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

/-- Step functions exist. -/
theorem exists_step {r₁ : ℝ} (hr : 0 < r₁) : ∃ f : ℝ → ℝ, StepFunction r₁ f := by
  refine ⟨fun u => Real.smoothTransition ((u + r₁) / (2 * r₁)), ?_, fun u hu => ?_, fun u hu => ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))

/-- Concentrated laws of mass one exist. -/
theorem exists_law (b : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
    tsupport κ ⊆ Metric.closedBall b δ ∧ ∫ t, κ t = 1 := by
  let β : ContDiffBump b := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  exact ⟨β.normed volume, β.contDiff_normed, β.tsupport_normed_eq.subset,
    β.integral_normed⟩

namespace RetracedRay

variable {r : ℕ} {D : RetracedRay r} {v : Fin 4 → Point} {L : ℝ} {row : Row}

/-- The centres of the chain are the places of the orbit, moved by one mark. -/
theorem markCenter_eq (h : D.Fits row L) {y : Path} (h0 : y 0 = D.base)
    (hy : ∀ l, D.center l.castSucc = y (lateTime L D.delay l)) (j : Fin (r + 3)) :
    D.markCenter (j - 1) = y (placeTime L D.delay j) := by
  obtain ⟨h1, h2⟩ := next_mark (r := r)
  have h3 (j : Fin (r + 3)) : D.markCenter j = y (placeTime L D.delay (j + 1)) := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · rw [zero_add]
      exact h0.symm
    · rw [Fin.succ_last, h1]
      exact h.returns.trans h0.symm
    · rw [h2]
      exact hy j
  rw [h3, sub_add_cancel]

/-- **The trace near a retraced ray.** -/
theorem Fits.evaluation (h : D.Fits row L) (hv : AffineIndependent ℝ v) (hL : 0 < L)
    (forbidden : ForbiddenTrace) (comparison : LocalComparison) (regular : ModelsRegular)
    (front : WedgeFrontKernel) (hm : HasModels v D row) {K : Set Path} {O : DirectedOrbit v L}
    (cover : OrbitCover K fun _ : Unit => O) (hiso : ∃ ε : ℝ, 0 < ε ∧ IsolatedPeriod v L ε)
    (hbase : O.path 0 = D.base) (hdir : O.dir = D.frame 0)
    (hy : ∀ l, D.center l.castSucc = O.path (lateTime L D.delay l))
    (hplace : ∀ y ∈ rays v L, y 0 = O.path 0 →
      (∀ l, y (lateTime L D.delay l) = O.path (lateTime L D.delay l)) → y = O.path)
    (B : DirichletEigenbasis (tetrahedronInterior v)) :
    ∃ δ ε η : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < η ∧ ∀ χ : ℝ → ℝ, CircleCutoff χ δ →
      ∀ ρ : ℝ → ℝ, WindowCutoff ρ L ε → ∀ (m : ℕ) (θ : (Fin (m + 1) → ℝ) → ℝ), Sampling θ ρ η →
        ∀ A : MarkedPoint m → ℝ, Selects v L K θ A → RapidDecay fun k =>
          dirichletTrace B (fun z => A z * θ z.2) k - rowCircle χ L row k := by
  have hsum : ∑ l, D.delay l < L := by linarith [h.total, h.start_pos, h.reach_pos]
  have hcenter := markCenter_eq h hbase hy
  obtain ⟨R, hR, normal⟩ := orbit_normal_form cover forbidden hv B hL hiso (q := fun _ => r + 1)
    (a := fun _ => D.delay) (fun _ => UnfoldsTo.delay_pos h.unfolds) (fun _ => hsum)
      (fun _ => hplace)
  obtain ⟨δ₀, hδ₀, chain⟩ := h.exists_chain hL front regular
  obtain ⟨R', hR', t, ht, piece⟩ := h.exists_piece hv comparison regular hm
  obtain ⟨c, hc, r₀, hr₀, chain⟩ := chain (min R R') (lt_min hR hR')
  have hnear (j : Fin (r + 3)) : ∃ s : ℝ, 0 < s ∧ ∀ u, |u| ≤ s →
      c (j - 1) =ᶠ[𝓝 (O.path (placeTime L D.delay j + u))] 1 := by
    have h1 : {z | c (j - 1) =ᶠ[𝓝 z] 1} ∈ 𝓝 (O.path (placeTime L D.delay j + 0)) := by
      rw [add_zero, ← hcenter]
      exact eventually_eventually_nhds.mpr (hc (j - 1)).2.2.2
    have h2 : ContinuousAt (fun u => O.path (placeTime L D.delay j + u)) 0 := by fun_prop
    obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff.mp (h2.eventually h1)
    refine ⟨s / 2, half_pos hs, fun u hu => h3 ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  choose s hs hnear using hnear
  obtain ⟨s₀, hs₀, hle⟩ := exists_pos_le_all hs
  let r₁ := min (min R r₀ / 2) s₀
  have hr₁ : 0 < r₁ := lt_min (half_pos (lt_min hR hr₀)) hs₀
  have hr₁' : r₁ < min R r₀ :=
    (min_le_left _ _).trans_lt (half_lt_self (lt_min hR hr₀))
  obtain ⟨f, hf⟩ := exists_step hr₁
  obtain ⟨t', ht', chain⟩ := chain r₁ hr₁ (hr₁'.trans_le (min_le_right _ _)) f hf
  obtain ⟨δ, hδ, normal⟩ := normal r₁ hr₁ (hr₁'.trans_le (min_le_left _ _)) f hf
    (fun _ j => c (j - 1)) (fun _ j => (hc (j - 1)).1) (fun _ j => by
      rw [← hcenter]
      exact (hc (j - 1)).2.2.1.trans (Metric.ball_subset_ball (min_le_left _ _)))
    (fun _ j u hu => hnear j u ((hu.trans (min_le_right _ _)).trans (hle j)))
  let δ' := min δ (min t t')
  have hδ' : 0 < δ' := lt_min hδ (lt_min ht ht')
  choose κ k1 k2 k3 using fun l => exists_law (D.delay l) hδ'
  obtain ⟨ε₀, hε₀, η₀, hη₀, normal⟩ := normal (fun _ => κ) (fun _ => k1)
    (fun _ l => (k2 l).trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
      (fun _ => k3)
  let ε := min ε₀ (min t t')
  let η := min η₀ (min t t')
  have hε : 0 < ε := lt_min hε₀ (lt_min ht ht')
  have hη : 0 < η := lt_min hη₀ (lt_min ht ht')
  refine ⟨δ₀, ε, η, hδ₀, hε, hη, fun χ hχ ρ hρ m θ hθ A hA => ?_⟩
  obtain ⟨g, hg, hdecay⟩ := normal ε hε (min_le_left _ _) η hη (min_le_left _ _) ρ hρ m θ hθ A hA
  obtain ⟨g1, g2, g3, g4⟩ := hg ()
  have laws : DelayLaws D.delay L δ' ε η κ ρ (g ()) := ⟨k1, k2, k3, hρ, g1, g2, g3, g4⟩
  have h1 := piece c (fun j => (hc j).mono (min_le_right _ _)) f hf.smooth δ' ε η
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) κ ρ (g ()) laws B
  have h2 := chain δ' ε η ((min_le_right _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      κ ρ (g ()) laws χ hχ
  have h3 := (hdecay.add h1).add h2
  refine (congrArg RapidDecay (funext fun k => ?_)).mpr h3
  have h4 := dirichletTrace_orbitWeight B O hbase hdir f c (g ()) κ k
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change _ = dirichletTrace B (fun z => A z * θ z.2) k -
    dirichletTrace B (orbitWeight O f (fun j => c (j - 1)) (g ()) κ) k + _ + _
  rw [h4]
  ring

end RetracedRay

/-- **Evaluation of the carriers of retraced perpendiculars.** -/
theorem evaluationOf_retracedPerpendicular (forbidden : ForbiddenTrace)
    (comparison : LocalComparison) (regular : ModelsRegular) (front : WedgeFrontKernel)
    (finite : FiniteCarriers) (isolation : PeriodIsolation) :
    EvaluationOf RetracedPerpendicular := by
  classical
  intro v hv hshape B L hL hfa n rows hcensus _ K hK carried hcarried ⟨i, hi, hret⟩
  have hsub := carrier_subset hK
  obtain ⟨d, e, e', φ, c, ε, F⟩ := exists_retracedFeet (rows i) hret
  have hP := F.perpendicular
  have hseg := hP.contactSet_eq (rows i).cycle_contact (rows i).cycle_feasible
    (rows i).cycle_clock
  have hcar := (hcarried i).mp hi
  have hcover := retracedOrbitCover v hv hshape L hL hfa n rows hcensus i hret K hK hcar
  obtain ⟨x, hx, hxL, hA, hB⟩ := F.exists_base_radius
  obtain ⟨y, hyK, hy, hrange⟩ := F.exists_runs hsub hcover (hseg ▸ hcar) x
  have hper := PeriodicRay.periodic (hsub hyK)
  have hone : carried = {i} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun hj => hj ▸ hi⟩
    have h1 := F.carries_unique hsub hy hrange hyK ((hcarried j).mp hj)
    exact hcensus.injOn (mem_univ j) (mem_univ i) (h1.trans hseg.symm)
  obtain ⟨O, hO, hOd⟩ := F.exists_directedOrbit (hsub hyK) hx (by linarith) hy
  obtain ⟨r, D, a, hD, hmodels, hbase, hframe, hcenter, ha, haL, htimes⟩ :=
    F.exists_ray hret.1 hx hxL hA hB hper hy
  subst hO
  have h0 : O.path 0 = mirrorFoot v (rows i).ρ (rows i).s + x • d := by
    rw [hy 0 ⟨by linarith, by linarith⟩, zero_sub, abs_neg, abs_of_pos hx]
  obtain ⟨hfin, hdis, hcomp⟩ := finite v hv hshape L hL hfa.ge
  have cover := orbitCover_single hfin hdis hcomp hK O hrange
  have hplace : ∀ z ∈ rays v L, z 0 = O.path 0 →
      (∀ l, z (lateTime L D.delay l) = O.path (lateTime L D.delay l)) → z = O.path := by
    intro z hz _ hzl
    have hpoint (t : ℝ) (ht : t ∈ ({x + x, x + x + a, L / 2 - a, L / 2} : Set ℝ))
        (ht' : t ∈ Icc x (x + L / 2)) :
        z t = mirrorFoot v (rows i).ρ (rows i).s + (t - x) • d := by
      obtain ⟨l, hl⟩ := htimes t ht
      rw [← hl, hzl l, hl, hy t ⟨by linarith [ht'.1], ht'.2⟩,
        abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    refine RetracedFeet.runs_unique hL (PeriodicRay.periodic hz) hper
      (F.runs_of_visits hz hx (by linarith) ha ?_ ?_ ?_ ?_) hy
    · rw [hpoint _ (by simp) ⟨by linarith, by linarith⟩, add_sub_cancel_right]
    · rw [hpoint _ (by simp) ⟨by linarith, by linarith⟩]
      congr 2
      ring
    · rw [hpoint _ (by simp) ⟨by linarith, by linarith⟩]
      congr 2
      ring
    · exact hpoint _ (by simp) ⟨by linarith, by linarith⟩
  obtain ⟨δ, ε', η, hδ, hε, hη, heval⟩ := hD.evaluation hv hL forbidden comparison regular front
    hmodels cover (isolation v hv hshape L hL hfa.ge) (h0.trans hbase.symm)
      (hOd.trans hframe.symm) hcenter hplace B
  refine ⟨0, δ, ε', η, hδ, hε, hη, fun χ hχ ρ hρ m θ hθ A' hA' => ⟨0, ?_⟩⟩
  have h1 := heval χ hχ ρ hρ m θ hθ A' hA'
  rw [hone]
  simpa using h1

end HearingTetrahedra.Wave.RowEvaluation
