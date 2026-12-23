import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyPiece
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyCells
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rapid decay for compact families of rays without the image law

The trace localized near a compact family of periodic rays which run along no edge and do not
follow the image law decays rapidly. Finitely many cells cover the family, the weight is expanded
into the products of the cutoffs of the cells and cut into pieces with nearly constant delays, and
each piece is a finite sum of chains of free waves without stationary point.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

/-- Finitely many positive numbers have a positive lower bound below any positive number. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) {a : ℝ}
    (ha : 0 < a) : ∃ b, 0 < b ∧ b ≤ a ∧ ∀ i, b ≤ f i := by
  have : Fintype ι := Fintype.ofFinite ι
  have h (s : Finset ι) : ∃ b, 0 < b ∧ b ≤ a ∧ ∀ i ∈ s, b ≤ f i := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨a, ha, le_rfl, by simp⟩
    | insert j s _ ih =>
      obtain ⟨b, hb, hba, h⟩ := ih
      refine ⟨min b (f j), lt_min hb (hf j), (min_le_left _ _).trans hba, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨b, hb, hba, h1⟩ := h Finset.univ
  exact ⟨b, hb, hba, fun i => h1 i (Finset.mem_univ i)⟩

/-- **Rapid decay without the image law.** A compact family of periodic rays that is closed under
time shifts, isolated among the rays of the period, runs along no edge and nowhere follows the
image law contributes a rapidly decaying trace. -/
theorem rapidWithoutImages (forbidden : ForbiddenTrace) : RapidWithoutImages := by
  intro v L K hv hL B ⟨ε₀, hε₀, hiso⟩ hK hsub hrest _ hchart hedge hno n rows
  classical
  -- a cell for every ray of the family
  have hcell (y : K) : Nonempty (DecayCell v L y.1) :=
    exists_decayCell hv hL (hsub y.2) (hchart _ y.2) (hedge _ y.2) (hno _ y.2)
  let C (y : K) : DecayCell v L y.1 := Classical.choice (hcell y)
  -- the other rays differ from the ray at one of the places of its cell
  have hsep (y : K) : ∃ σ : ℝ, 0 < σ ∧ ∀ y' ∈ rays v L \ K,
      σ ≤ ∑ i : Fin ((C y).size + 2),
        dist (y' ((C y).τ i.castSucc)) (y.1 ((C y).τ i.castSucc)) := by
    let f (y' : Path) : ℝ := ∑ i : Fin ((C y).size + 2),
      dist (y' ((C y).τ i.castSucc)) (y.1 ((C y).τ i.castSucc))
    have hf : Continuous f := continuous_finsetSum _ fun i _ =>
      (continuous_eval_const (F := Path) _).dist continuous_const
    rcases (rays v L \ K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y' hy' => by
        rw [h] at hy'
        exact absurd hy' (notMem_empty _)⟩
    obtain ⟨y₁, hy₁, hmin⟩ := hrest.exists_isMinOn h hf.continuousOn
    refine ⟨f y₁, ?_, fun y' hy' => hmin hy'⟩
    refine (Finset.sum_nonneg fun _ _ => dist_nonneg).lt_of_ne fun h0 => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg).mp h0.symm
    have h2 : y₁ = y.1 := (C y).unique y₁ hy₁.1 fun i =>
      dist_eq_zero.mp (h1 i (Finset.mem_univ i))
    exact hy₁.2 (h2 ▸ y.2)
  choose σ hσ hfar using hsep
  -- the radii and the finite cover
  let r (y : K) : ℝ := min ((C y).margin / 128) (σ y / (8 * ((C y).size + 2)))
  have hr (y : K) : 0 < r y :=
    lt_min (div_pos (C y).margin_pos (by norm_num)) (div_pos (hσ y) (by positivity))
  let V (y : K) : Set Path :=
    {y' | ∀ i : Fin ((C y).size + 2),
      dist (y' ((C y).τ i.castSucc)) (y.1 ((C y).τ i.castSucc)) < r y / 4}
  have hVo (y : K) : IsOpen (V y) := by
    have h : V y = ⋂ i : Fin ((C y).size + 2),
        {y' : Path | dist (y' ((C y).τ i.castSucc)) (y.1 ((C y).τ i.castSucc)) < r y / 4} := by
      ext y'
      simp [V]
    rw [h]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_eval_const (F := Path) _).dist continuous_const) continuous_const
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hVo fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, fun i => by
      rw [dist_self]
      exact div_pos (hr _) (by norm_num)⟩
  -- the width of the time averages
  obtain ⟨ρ, hρ, hρL, hρr⟩ := exists_pos_le_of_finite (fun γ : F => r γ.1 / 16)
    (fun γ => div_pos (hr _) (by norm_num)) (a := L / 16) (by positivity)
  let Fam : CellFamily v L F :=
    { ray := fun γ => γ.1.1
      cell := fun γ => C γ.1
      radius := fun γ => r γ.1
      radius_le := fun γ => by
        have h := min_le_left ((C γ.1).margin / 128) (σ γ.1 / (8 * ((C γ.1).size + 2)))
        change 128 * r γ.1 ≤ _
        change r γ.1 ≤ _ at h
        linarith
      width := ρ
      width_pos := hρ
      width_le := fun γ => by linarith [hρr γ]
      width_period := by linarith }
  obtain ⟨R₀, hR₀, hR₀in, hR₀tet⟩ := exists_inside_ball hv
  refine ⟨0, 1, min ε₀ (ρ / 64), ρ / 4, one_pos, lt_min hε₀ (by positivity), by positivity,
    fun χ _ ρ₀ hρ₀ m θ hθ A hA => ⟨0, ?_⟩⟩
  simp only [zero_mul, sub_zero, Polynomial.eval_zero, Finset.sum_empty]
  -- the cutoff of the positions
  let b : ContDiffBump (0 : Point) :=
    ⟨R₀ + L + 1, R₀ + L + 2, by linarith, by linarith⟩
  have hb1 (x : Point) (hx : ‖x‖ ≤ R₀ + L + 1) : b x = 1 :=
    b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
  let W (z : MarkedPoint m) : ℝ := θ z.2 * ∏ j, b (z.1 j)
  have hW : ContDiff ℝ ∞ W :=
    (hθ.smooth.comp contDiff_snd).mul (contDiff_prod fun j _ =>
      b.contDiff.comp ((contDiff_apply ℝ Point j).comp contDiff_fst))
  have hWsupp (z : MarkedPoint m) (hz : W z ≠ 0) :
      (∀ j, z.1 j ∈ Metric.closedBall (0 : Point) (R₀ + L + 2)) ∧ z.2 ∈ tsupport θ := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    refine ⟨fun j => ?_, subset_tsupport _ h1⟩
    have h3 : z.1 j ∈ Function.support b := Finset.prod_ne_zero_iff.mp h2 j (Finset.mem_univ j)
    rw [b.support_eq] at h3
    exact Metric.ball_subset_closedBall h3
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro ((isCompact_univ_pi fun _ : Fin (m + 1) =>
      isCompact_closedBall (0 : Point) (R₀ + L + 2)).prod hθ.compact) fun z hz => ?_
    by_contra h
    exact hz ⟨fun j _ => (hWsupp z h).1 j, (hWsupp z h).2⟩
  have hWθ : tsupport W ⊆ Prod.snd ⁻¹' tsupport θ :=
    closure_minimal (fun z hz => (hWsupp z hz).2)
      ((isClosed_tsupport θ).preimage continuous_snd)
  -- the cutoffs of the cells
  let h (γ : F) (z : MarkedPoint m) : ℝ :=
    ∏ i : Fin ((Fam.cell γ).size + 2),
      plateau (Fam.radius γ) (nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z)
  have hh (γ : F) : ContDiff ℝ ∞ (h γ) :=
    contDiff_prod fun i _ => (contDiff_plateau _).comp (contDiff_nearMeanSq _ _ _)
  let G (z : MarkedPoint m) : ℝ := 1 - ∏ γ : F, (1 - h γ z)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_const.sub (contDiff_prod fun γ _ => contDiff_const.sub (hh γ))
  -- facts on the delays
  have htime (γ : F) (i) : 0 ≤ Fam.time γ i ∧ Fam.time γ i ≤ 2 * L := by
    have h1 := (Fam.cell γ).mem_Icc i
    exact ⟨(Fam.cell γ).start_nonneg.trans h1.1, h1.2.trans (by
      linarith [(Fam.cell γ).start_le])⟩
  have hgapθ (s) (hs : s ∈ tsupport θ) (j) : 0 < s j ∧ s j < ρ / 4 := hθ.gap s hs j
  have hperθ (s) (hs : s ∈ tsupport θ) : |∑ j, s j - L| < min ε₀ (ρ / 64) := by
    have h1 := hρ₀.support (hθ.total s hs)
    rw [abs_lt]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the weight of the carrier agrees with the sum of the cells near every visited tuple
  have hmain : RapidDecay fun k => dirichletTrace B (fun z => A z * θ z.2) k -
      dirichletTrace B (fun z => W z * G z) k := by
    have h1 : ContDiff ℝ ∞ fun z => A z * θ z.2 := hA.smooth.mul (hθ.smooth.comp contDiff_snd)
    have h1c : HasCompactSupport fun z => A z * θ z.2 := hA.compact.mul_right
    have h1θ : tsupport (fun z => A z * θ z.2) ⊆ Prod.snd ⁻¹' tsupport θ :=
      closure_minimal (fun z hz => subset_tsupport θ (mul_ne_zero_iff.mp hz).2)
        ((isClosed_tsupport θ).preimage continuous_snd)
    have h2θ : tsupport (fun z => W z * G z) ⊆ Prod.snd ⁻¹' tsupport θ :=
      tsupport_mul_subset_left.trans hWθ
    have hboth (z) (hz : z ∈ tsupport (fun z => A z * θ z.2) ∪ tsupport fun z => W z * G z) :
        z.2 ∈ tsupport θ := hz.elim (fun hz => h1θ hz) fun hz => h2θ hz
    refine rapidDecay_sub_of_eventuallyEq forbidden hv B h1 h1c (hW.mul hG) hWc.mul_right
      (fun z hz j => (hgapθ _ (hboth z hz) j).1) fun z hz y hy hvis => ?_
    have hzθ := hboth z hz
    have hT : ∑ j, z.2 j = L := by
      have h3 := abs_lt.mp (hperθ _ hzθ)
      have h4 := min_le_left ε₀ (ρ / 64)
      exact hiso _ ⟨by linarith [h3.1], by linarith [h3.2]⟩ ⟨y, hy⟩
    have hper : Function.Periodic y L := hT ▸ PeriodicRay.periodic hy
    have hlip (a b : ℝ) : dist (y a) (y b) ≤ |a - b| := by
      have h3 := (lipschitz_of_periodicRay hy).dist_le_mul a b
      rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h3
    have hyL : y ∈ rays v L := by
      change PeriodicRay v L y
      exact hT ▸ hy
    have hsum (γ : F) (i) : 1 ≤ ∑ j, nearWeight ρ (Fam.time γ i) z.2 j := by
      refine one_le_sum_nearWeight hρ (fun j => (hgapθ _ hzθ j).1.le)
        (fun j => by linarith [(hgapθ _ hzθ j).2]) (hT ▸ hL) (htime γ i).1 ?_
      rw [hT]
      linarith [(htime γ i).2]
    have hnear (γ : F) (i) (j) (hj : nearWeight ρ (Fam.time γ i) z.2 j ≠ 0) :
        dist (z.1 j) (y (Fam.time γ i)) ≤ ρ := by
      obtain ⟨k, _, h3⟩ := exists_near_of_nearWeight_ne_zero hρ hj
      rw [hT] at h3
      have h4 := hlip (markTime z.2 j + k * L) (Fam.time γ i)
      rw [hper.nat_mul k, ← hvis j] at h4
      exact h4.trans h3.le
    have hbone : ∀ᶠ u : MarkedPoint m in 𝓝 z, ∀ j, b (u.1 j) = 1 := by
      refine eventually_all.mpr fun j => ?_
      have h3 : ‖z.1 j‖ < R₀ + L + 1 := by
        have h4 := hR₀in (z.1 j) (hvis j ▸ PeriodicRay.inside hy _)
        linarith
      have hc : Continuous fun u : MarkedPoint m => ‖u.1 j‖ :=
        ((continuous_apply j).comp continuous_fst).norm
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h3)] with u hu
      exact hb1 _ hu.le
    have hWz : ∀ᶠ u : MarkedPoint m in 𝓝 z, W u = θ u.2 := by
      filter_upwards [hbone] with u hu
      simp only [W, hu, Finset.prod_const_one, mul_one]
    have hmean (γ : F) (i) : ContinuousAt
        (fun u : MarkedPoint m => nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) u) z :=
      (contDiff_nearMeanSq _ _ _).continuous.continuousAt
    by_cases hyK : y ∈ K
    · have hAz : A =ᶠ[𝓝 z] 1 := hA.one z ⟨hzθ, hT, y, hyK, hvis⟩
      have hGz : ∀ᶠ u : MarkedPoint m in 𝓝 z, G u = 1 := by
        obtain ⟨γ₀, hγ₀, hyV⟩ : ∃ γ₀ ∈ F, y ∈ V γ₀ := by
          simpa only [mem_iUnion, exists_prop] using hF hyK
        obtain ⟨γ, hγ⟩ : ∃ γ : F, γ = ⟨γ₀, hγ₀⟩ := ⟨_, rfl⟩
        have h3 : ∀ᶠ u : MarkedPoint m in 𝓝 z, ∀ i : Fin ((Fam.cell γ).size + 2),
            nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) u < (Fam.radius γ / 2) ^ 2 := by
          refine eventually_all.mpr fun i => (hmean γ i).eventually (gt_mem_nhds ?_)
          have hRγ : 16 * ρ ≤ Fam.radius γ := Fam.width_le γ
          have h4 : dist (y (Fam.time γ i)) (Fam.center γ i) < Fam.radius γ / 4 := by
            subst hγ
            exact hyV i
          have h5 : nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z ≤
              (Fam.radius γ / 4 + ρ) ^ 2 := by
            refine nearMeanSq_le (hsum γ i) fun j hj => ?_
            rw [← dist_eq_norm]
            have h6 := dist_triangle (z.1 j) (y (Fam.time γ i)) (Fam.center γ i)
            linarith [hnear γ i j hj]
          refine h5.trans_lt (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
        filter_upwards [h3] with u hu
        have h4 : h γ u = 1 := Finset.prod_eq_one fun i _ =>
          plateau_eq_one (by linarith [Fam.width_le γ, Fam.width_pos]) (hu i).le
        have h5 : ∏ γ : F, (1 - h γ u) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ γ) (by rw [h4, sub_self])
        simp only [G, h5, sub_zero]
      filter_upwards [hAz, hWz, hGz] with u h3 h4 h5
      rw [h3, h4, h5, Pi.one_apply, one_mul, mul_one]
    · have hAz : A =ᶠ[𝓝 z] 0 := hA.zero z ⟨hzθ, hT, y, ⟨hyL, hyK⟩, hvis⟩
      have hGz : ∀ᶠ u : MarkedPoint m in 𝓝 z, G u = 0 := by
        have h3 (γ : F) : ∀ᶠ u : MarkedPoint m in 𝓝 z, h γ u = 0 := by
          have hRγ : 16 * ρ ≤ Fam.radius γ := Fam.width_le γ
          have hR0 : 0 < Fam.radius γ := hr γ.1
          obtain ⟨i, hi⟩ : ∃ i : Fin ((Fam.cell γ).size + 2),
              8 * Fam.radius γ ≤ dist (y (Fam.time γ i)) (Fam.center γ i) := by
            by_contra hcon
            push Not at hcon
            have h4 : ∑ i : Fin ((C γ.1).size + 2),
                dist (y ((C γ.1).τ i.castSucc)) (γ.1.1 ((C γ.1).τ i.castSucc)) <
                ∑ _i : Fin ((C γ.1).size + 2), 8 * r γ.1 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcon i
            have h5 := hfar γ.1 y ⟨hyL, hyK⟩
            have h6 := min_le_right ((C γ.1).margin / 128)
              (σ γ.1 / (8 * ((C γ.1).size + 2)))
            change r γ.1 ≤ _ at h6
            rw [le_div_iff₀ (by positivity)] at h6
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
            push_cast at h4
            linarith
          have h4 : (2 * Fam.radius γ) ^ 2 ≤
              nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z := by
            refine le_nearMeanSq (by linarith) (hsum γ i) fun j hj => ?_
            rw [← dist_eq_norm]
            have h5 := dist_triangle (y (Fam.time γ i)) (z.1 j) (Fam.center γ i)
            rw [dist_comm (y (Fam.time γ i)) (z.1 j)] at h5
            linarith [hnear γ i j hj]
          have h5 : Fam.radius γ ^ 2 < nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z :=
            (pow_lt_pow_left₀ (by linarith) hR0.le two_ne_zero).trans_le h4
          filter_upwards [(hmean γ i).eventually (lt_mem_nhds h5)] with u hu
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          by_contra h6
          exact lt_asymm hu (lt_of_plateau_ne_zero h6)
        filter_upwards [eventually_all.mpr h3] with u hu
        simp only [G, hu, sub_zero, Finset.prod_const_one, sub_self]
      filter_upwards [hAz, hGz] with u h3 h4
      rw [h3, h4, Pi.zero_apply, zero_mul, mul_zero]
  -- every product of cutoffs has a rapidly decaying trace
  have hprod : RapidDecay (dirichletTrace B fun z => W z * G z) := by
    refine rapidDecay_one_sub_prod B h hh Finset.univ W hW hWc fun S _ hS => ?_
    have hP : ContDiff ℝ ∞ fun z => ∏ γ ∈ S, h γ z := contDiff_prod fun γ _ => hh γ
    have hwS : ContDiff ℝ ∞ fun z => W z * ∏ γ ∈ S, h γ z := hW.mul hP
    have hwSc : HasCompactSupport fun z => W z * ∏ γ ∈ S, h γ z := hWc.mul_right
    have hwSθ : tsupport (fun z => W z * ∏ γ ∈ S, h γ z) ⊆ Prod.snd ⁻¹' tsupport θ :=
      tsupport_mul_subset_left.trans hWθ
    have hcellS (z) (hz : z ∈ tsupport fun z => W z * ∏ γ ∈ S, h γ z) (γ) (hγ : γ ∈ S) (i) :
        nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z ≤ Fam.radius γ ^ 2 := by
      have hclosed : IsClosed {z : MarkedPoint m |
          nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z ≤ Fam.radius γ ^ 2} :=
        isClosed_le (contDiff_nearMeanSq _ _ _).continuous continuous_const
      refine closure_minimal (fun u hu => ?_) hclosed hz
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 γ hγ
      have h2 := Finset.prod_ne_zero_iff.mp h1 i (Finset.mem_univ i)
      exact (lt_of_plateau_ne_zero h2).le
    by_cases hray : ∃ y₀ ∈ rays v L, ∀ γ ∈ S, ∀ i,
        dist (y₀ (Fam.time γ i)) (Fam.ray γ (Fam.time γ i)) ≤ 2 * Fam.radius γ
    swap
    · refine forbidden v hv B m _ hwS hwSc (fun z hz j => (hgapθ _ (hwSθ hz) j).1)
        fun z hz y hy hvis => hray ?_
      have hzθ : z.2 ∈ tsupport θ := hwSθ hz
      have hT : ∑ j, z.2 j = L := by
        have h3 := abs_lt.mp (hperθ _ hzθ)
        have h4 := min_le_left ε₀ (ρ / 64)
        exact hiso _ ⟨by linarith [h3.1], by linarith [h3.2]⟩ ⟨y, hy⟩
      have hper : Function.Periodic y L := hT ▸ PeriodicRay.periodic hy
      refine ⟨y, show PeriodicRay v L y from hT ▸ hy, fun γ hγ i => ?_⟩
      have hRγ : 16 * ρ ≤ Fam.radius γ := Fam.width_le γ
      by_contra hcon
      have hsum : 1 ≤ ∑ j, nearWeight ρ (Fam.time γ i) z.2 j := by
        refine one_le_sum_nearWeight hρ (fun j => (hgapθ _ hzθ j).1.le)
          (fun j => by linarith [(hgapθ _ hzθ j).2]) (hT ▸ hL) (htime γ i).1 ?_
        rw [hT]
        linarith [(htime γ i).2]
      have h1 : (dist (y (Fam.time γ i)) (Fam.center γ i) - ρ) ^ 2 ≤
          nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z := by
        have h0 : dist (y (Fam.time γ i)) (Fam.center γ i) =
            dist (y (Fam.time γ i)) (Fam.ray γ (Fam.time γ i)) := rfl
        refine le_nearMeanSq (by linarith [not_le.mp hcon]) hsum fun j hj => ?_
        obtain ⟨k, _, h3⟩ := exists_near_of_nearWeight_ne_zero hρ hj
        rw [hT] at h3
        have h4 := (lipschitz_of_periodicRay hy).dist_le_mul (markTime z.2 j + k * L)
          (Fam.time γ i)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, hper.nat_mul k, ← hvis j] at h4
        rw [← dist_eq_norm]
        have h5 := dist_triangle (y (Fam.time γ i)) (z.1 j) (Fam.center γ i)
        rw [dist_comm (y (Fam.time γ i)) (z.1 j)] at h5
        linarith
      have h2 := h1.trans (hcellS z hz γ hγ i)
      have h3 := (abs_le_of_sq_le_sq' h2 (by linarith [Fam.width_pos])).2
      exact hcon (show dist (y (Fam.time γ i)) (Fam.center γ i) ≤ _ by
        linarith [Fam.width_pos])
    obtain ⟨y₀, hy₀, hy₀S⟩ := hray
    obtain ⟨β, hβ, hmax⟩ := S.exists_max_image (fun γ => (Fam.cell γ).margin) hS
    -- cut the delays into small boxes
    let δ : ℝ := ρ / (64 * (m + 1))
    have hδ : 0 < δ := div_pos hρ (by positivity)
    obtain ⟨T, hTθ, hTfin, hTcov⟩ := Metric.finite_approx_of_totallyBounded
      hθ.compact.totallyBounded (δ / 2) (by positivity)
    let q (s₀ : Fin (m + 1) → ℝ) (z : MarkedPoint m) : ℝ :=
      ∏ j, plateau δ ((z.2 j - s₀ j) ^ 2)
    have hq (s₀) : ContDiff ℝ ∞ (q s₀) := contDiff_prod fun j _ =>
      (contDiff_plateau _).comp
        ((((contDiff_apply ℝ ℝ j).comp contDiff_snd).sub contDiff_const).pow 2)
    have hcut : (fun z => W z * ∏ γ ∈ S, h γ z) = fun z =>
        (W z * ∏ γ ∈ S, h γ z) * (1 - ∏ s₀ ∈ hTfin.toFinset, (1 - q s₀ z)) := by
      funext z
      by_cases hz : W z = 0
      · rw [hz, zero_mul, zero_mul]
      have h1 := hTcov (hWsupp z hz).2
      simp only [mem_iUnion, exists_prop] at h1
      obtain ⟨s₀, hs₀, h2⟩ := h1
      have h3 : q s₀ z = 1 := by
        refine Finset.prod_eq_one fun j _ => plateau_eq_one hδ ?_
        have h4 := (dist_le_pi_dist z.2 s₀ j).trans (Metric.mem_ball.mp h2).le
        rw [Real.dist_eq] at h4
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [Finset.prod_eq_zero (hTfin.mem_toFinset.mpr hs₀) (by rw [h3, sub_self]), sub_zero,
        mul_one]
    rw [hcut]
    refine rapidDecay_one_sub_prod B q hq hTfin.toFinset _ hwS hwSc fun U hU hUne => ?_
    obtain ⟨s₀, hs₀U⟩ := hUne
    have hs₀ : s₀ ∈ tsupport θ := hTθ (hTfin.mem_toFinset.mp (hU hs₀U))
    have hQ : ContDiff ℝ ∞ fun z => ∏ s ∈ U, q s z := contDiff_prod fun s _ => hq s
    have hsub1 : tsupport (fun z => (W z * ∏ γ ∈ S, h γ z) * ∏ s ∈ U, q s z) ⊆
        tsupport fun z => W z * ∏ γ ∈ S, h γ z := tsupport_mul_subset_left
    refine Fam.rapidDecay_piece (s₀ := s₀) (ε := ε₀) hv B forbidden hiso hβ hmax hy₀ hy₀S
      (fun i => (hgapθ _ hs₀ i).1) (fun i => (hgapθ _ hs₀ i).2.le) ?_ (hwS.mul hQ)
      hwSc.mul_right (fun z hz j => (hgapθ _ (hwSθ (hsub1 hz)) j).1)
      (fun z hz => (hperθ _ (hwSθ (hsub1 hz))).trans_le (min_le_left _ _)) (fun z hz j => ?_)
      (fun z hz γ hγ i => hcellS z (hsub1 hz) γ hγ i) (fun j z p hzero hz hp => ?_)
      (fun j κ z hface ⟨γ, hγ, i, hc, hdist⟩ => ?_)
    · exact ((hperθ _ hs₀).trans_le (min_le_right _ _)).le
    · have hclosed : IsClosed {z : MarkedPoint m | |z.2 j - s₀ j| ≤ δ} :=
        isClosed_le (((continuous_apply j).comp continuous_snd).sub continuous_const).abs
          continuous_const
      refine closure_minimal (fun u hu => ?_) hclosed hz
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hu).2 s₀ hs₀U
      have h2 := Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)
      exact abs_le_of_sq_le_sq (lt_of_plateau_ne_zero h2).le hδ.le
    · -- the weight does not depend on marks away from the places
      have hx : b (z.1 j) = b p := by
        rw [hb1 _ (by linarith [hR₀tet _ hz]), hb1 _ (by linarith [hR₀tet _ hp])]
      have hbx (l : Fin (m + 1)) : b (update z.1 j p l) = b (z.1 l) := by
        by_cases hl : l = j
        · subst hl
          rw [update_self, hx]
        · rw [update_of_ne hl]
      have hmean (γ) (hγ : γ ∈ S) (i) :
          nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) (update z.1 j p, z.2) =
            nearMeanSq ρ (Fam.time γ i) (Fam.center γ i) z := by
        refine congrArg (smoothInv _ * ·) (Finset.sum_congr rfl fun l _ => ?_)
        by_cases hl : l = j
        · subst hl
          have h0 : nearWeight ρ (Fam.time γ i) z.2 l = 0 := hzero γ hγ i
          change nearWeight ρ _ z.2 l * _ = nearWeight ρ _ z.2 l * _
          rw [h0, zero_mul, zero_mul]
        · change _ * ‖update z.1 j p l - _‖ ^ 2 = _
          rw [update_of_ne hl]
      have hh' : ∏ γ ∈ S, h γ (update z.1 j p, z.2) = ∏ γ ∈ S, h γ z :=
        Finset.prod_congr rfl fun γ hγ => Finset.prod_congr rfl fun i _ => by
          rw [hmean γ hγ i]
      simp only [W, hbx, hh']
      rfl
    · -- the weight is even in the marks on a face
      have hcγ : ‖Fam.center γ i‖ ≤ R₀ :=
        hR₀in _ (PeriodicRay.inside (hsub γ.1.2) _)
      have hRγ : 128 * Fam.radius γ ≤ L := by
        have h1 := (Fam.cell γ).gap 0
        have h2 := (Fam.cell γ).strictMono.monotone (Fin.le_last (Fin.succ 0))
        have h3 := (Fam.cell γ).strictMono.monotone (Fin.zero_le (Fin.castSucc 0))
        rw [(Fam.cell γ).period] at h2
        linarith [Fam.radius_le γ]
      have hR0 : 0 < Fam.radius γ := hr γ.1
      have hsame (p : Point) (hp : ‖p - Fam.center γ i‖ ≤ 8 * Fam.radius γ) : b p = 1 := by
        refine hb1 _ ?_
        have h1 := norm_le_norm_add_norm_sub' p (Fam.center γ i)
        linarith
      have hmirror (p : Point) : ‖faceReflect v κ p - Fam.center γ i‖ =
          ‖p - Fam.center γ i‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        conv_lhs => rw [← faceReflect_of_bary_eq_zero hv κ hc]
        exact (faceReflect v κ).dist_map _ _
      have hbx (l : Fin (m + 1)) :
          b (update z.1 j (faceReflect v κ (z.1 j)) l) = b (z.1 l) := by
        by_cases hl : l = j
        · subst hl
          rw [update_self, hsame _ ((hmirror _).trans_le hdist), hsame _ hdist]
        · rw [update_of_ne hl]
      have hmean (γ') (hγ' : γ' ∈ S) (i') :
          nearMeanSq ρ (Fam.time γ' i') (Fam.center γ' i')
              (update z.1 j (faceReflect v κ (z.1 j)), z.2) =
            nearMeanSq ρ (Fam.time γ' i') (Fam.center γ' i') z := by
        refine congrArg (smoothInv _ * ·) (Finset.sum_congr rfl fun l _ => ?_)
        by_cases hl : l = j
        · subst hl
          by_cases h0 : nearWeight ρ (Fam.time γ' i') z.2 l = 0
          · change nearWeight ρ _ z.2 l * _ = nearWeight ρ _ z.2 l * _
            rw [h0, zero_mul, zero_mul]
          have h1 := hface γ' hγ' i' h0
          have h2 : ‖faceReflect v κ (z.1 l) - Fam.center γ' i'‖ =
              ‖z.1 l - Fam.center γ' i'‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm]
            conv_lhs => rw [← faceReflect_of_bary_eq_zero hv κ h1]
            exact (faceReflect v κ).dist_map _ _
          change _ * ‖update z.1 l (faceReflect v κ (z.1 l)) l - _‖ ^ 2 = _
          rw [update_self, h2]
        · change _ * ‖update z.1 j (faceReflect v κ (z.1 j)) l - _‖ ^ 2 = _
          rw [update_of_ne hl]
      have hh' : ∏ γ ∈ S, h γ (update z.1 j (faceReflect v κ (z.1 j)), z.2) =
          ∏ γ ∈ S, h γ z :=
        Finset.prod_congr rfl fun γ' hγ' => Finset.prod_congr rfl fun i' _ => by
          rw [hmean γ' hγ' i']
      simp only [W, hbx, hh']
      rfl
  exact rapidDecay_of_eq (hmain.add hprod) fun k => by ring

end HearingTetrahedra.Wave.ImageEvaluation
