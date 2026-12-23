import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyCell

/-!
# The weight near the places of a family of cells

The weight that keeps the marks near the places does not change the trace, it is even under the
mirrors of the faces of the places, and unfolded tuples are straightened up to a mark.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {m : ℕ} {ι : Type*}

/-- The weight that keeps the marks near the places close to the positions of the rays does not
change the trace. -/
theorem CellFamily.rapidDecay_sub_near (F : CellFamily v L ι) (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (forbidden : ForbiddenTrace) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) (S : Finset ι) {s₀ : Fin (m + 1) → ℝ} (hpos : ∀ i, 0 < s₀ i)
    (hmesh : ∀ i, s₀ i ≤ F.width / 4) (htotal : |∑ i, s₀ i - L| ≤ F.width / 64)
    {w : MarkedPoint m → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hgap : ∀ z ∈ tsupport w, ∀ j, 0 < z.2 j)
    (hperiod : ∀ z ∈ tsupport w, |∑ j, z.2 j - L| < ε)
    (hbox : ∀ z ∈ tsupport w, ∀ j, |z.2 j - s₀ j| ≤ F.width / (64 * (m + 1)))
    (hcell : ∀ z ∈ tsupport w, ∀ γ ∈ S, ∀ i,
      nearMeanSq F.width (F.time γ i) (F.center γ i) z ≤ F.radius γ ^ 2) :
    RapidDecay fun k => dirichletTrace B w k -
      dirichletTrace B (fun z => w z * F.near S s₀ z) k := by
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = F.width := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ F.width_pos
  have hρR (γ) : 16 * ρ ≤ F.radius γ := hρdef ▸ F.width_le γ
  have hρL : 16 * ρ ≤ L := hρdef ▸ F.width_period
  have hL : 0 < L := by linarith
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = ∑ i, s₀ i := ⟨_, rfl⟩
  rw [← hρdef, ← hT₀] at htotal
  have hT0 := abs_le.mp htotal
  have hT0pos : 0 < T₀ := by linarith
  -- the places lie in the first two periods
  have htime (γ i) : 0 ≤ F.time γ i ∧ F.time γ i ≤ 2 * L := by
    have h1 := (F.cell γ).mem_Icc i
    exact ⟨(F.cell γ).start_nonneg.trans h1.1, h1.2.trans (by
      linarith [(F.cell γ).start_le])⟩
  -- every time has a mark near it
  have hmark (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2 * L) : ∃ j, ∃ k < 8,
      |markTime s₀ j + (k : ℕ) * T₀ - a| ≤ ρ / 2 := by
    rw [hT₀]
    have h1 (i) : s₀ i ≤ ρ / 2 := by
      have h2 : s₀ i ≤ ρ / 4 := hρdef ▸ hmesh i
      linarith
    refine exists_mark_near (fun i => (hpos i).le) h1 (hT₀ ▸ hT0pos) ha ?_
    rw [← hT₀]
    linarith
  -- mark times stay close over the support
  have hr : (m + 1 : ℝ) * (ρ / (64 * (m + 1))) = ρ / 64 := by
    field_simp
  have hmove (s : Fin (m + 1) → ℝ) (hs : ∀ i, |s i - s₀ i| ≤ ρ / (64 * (m + 1))) (j : Fin (m + 1)) :
      |markTime s j - markTime s₀ j| ≤ ρ / 64 ∧ |∑ i, s i - T₀| ≤ ρ / 64 := by
    refine ⟨(abs_sum_sub_sum_le hs _).trans hr.le, ?_⟩
    rw [hT₀]
    exact (abs_sum_sub_sum_le hs _).trans hr.le
  have hclose (s : Fin (m + 1) → ℝ) (hs : ∀ i, |s i - s₀ i| ≤ ρ / (64 * (m + 1)))
      (j : Fin (m + 1)) (k : ℕ) (hk : k < 8) (a : ℝ) :
      |(markTime s j + k * ∑ i, s i - a) - (markTime s₀ j + k * T₀ - a)| ≤ ρ / 8 := by
    obtain ⟨h1, h2⟩ := hmove s hs j
    have h3 : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    have h4 : |(k : ℝ) * (∑ i, s i - T₀)| ≤ 7 * (ρ / 64) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    rw [show (markTime s j + k * ∑ i, s i - a) - (markTime s₀ j + k * T₀ - a) =
      (markTime s j - markTime s₀ j) + k * (∑ i, s i - T₀) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- the two weights agree near every visited tuple
  let E : MarkedPoint m → ℝ := F.near S s₀
  have hE : ContDiff ℝ ∞ E := F.contDiff_near S s₀
  have hwE : ContDiff ℝ ∞ fun z => w z * E z := hw.mul hE
  have hwEc : HasCompactSupport fun z => w z * E z := hwc.mul_right
  have hsubw : tsupport (fun z => w z * E z) ⊆ tsupport w := tsupport_mul_subset_left
  refine rapidDecay_sub_of_eventuallyEq forbidden hv B hw hwc hwE hwEc
    (fun z hz => hgap z (hz.elim id (hsubw ·))) fun z hz y hy hvis => ?_
  have hzw : z ∈ tsupport w := hz.elim id (hsubw ·)
  have hT : ∑ j, z.2 j = L := by
    have h1 := abs_lt.mp (hperiod z hzw)
    exact hiso _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨y, hy⟩
  have hper : Function.Periodic y L := hT ▸ PeriodicRay.periodic hy
  have hlip := lipschitz_of_periodicRay hy
  have hzbox : ∀ i, |z.2 i - s₀ i| ≤ ρ / (64 * (m + 1)) := hρdef ▸ hbox z hzw
  have hEone : ∀ᶠ u in 𝓝 z, F.near S s₀ u = 1 := by
    have h1 (j : Fin (m + 1)) (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2)) (k : ℕ)
        (hk : k < 8) :
        ∀ᶠ u : MarkedPoint m in 𝓝 z,
          (if |markTime s₀ j + k * ∑ l, s₀ l - F.time γ i| < 2 * F.width then
            plateau (8 * F.radius γ) (‖u.1 j - F.center γ i‖ ^ 2)
          else 1) = 1 := by
      rw [← hρdef, ← hT₀]
      split_ifs with hc
      swap
      · exact .of_forall fun _ => rfl
      have hRγ := hρR γ
      have hdist : ‖z.1 j - F.center γ i‖ < 4 * F.radius γ := by
        have h2 := abs_le.mp (hclose z.2 hzbox j k hk (F.time γ i))
        have h3 := abs_lt.mp hc
        have h4 : |markTime z.2 j + k * L - F.time γ i| ≤ 5 / 2 * ρ := by
          have h4' : |markTime z.2 j + k * ∑ l, z.2 l - F.time γ i| ≤ 5 / 2 * ρ := by
            rw [abs_le]
            constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
          rwa [hT] at h4'
        have h5 : dist (z.1 j) (y (F.time γ i)) ≤ 5 / 2 * ρ := by
          have h6 := hlip.dist_le_mul (markTime z.2 j + k * L) (F.time γ i)
          rw [NNReal.coe_one, one_mul, Real.dist_eq, hper.nat_mul k] at h6
          rw [hvis j]
          exact h6.trans h4
        have h7 : dist (y (F.time γ i)) (F.center γ i) ≤ F.radius γ + ρ := by
          by_contra hfar
          have hzpos := hgap z hzw
          have h8 (l) : z.2 l ≤ ρ / 2 := by
            have h9 := (abs_le.mp (hzbox l)).2
            have h10 : ρ / (64 * (m + 1)) ≤ ρ / 64 := by
              refine div_le_div_of_nonneg_left hρ.le (by norm_num) ?_
              have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              linarith
            have h11 : s₀ l ≤ ρ / 4 := hρdef ▸ hmesh l
            linarith
          have h12 := one_le_sum_nearWeight (s := z.2) (a := F.time γ i) hρ
            (fun l => (hzpos l).le) h8 (hT ▸ hL) (htime γ i).1
            (by rw [hT]; linarith [(htime γ i).2])
          have h13 : (dist (y (F.time γ i)) (F.center γ i) - ρ) ^ 2 ≤
              nearMeanSq ρ (F.time γ i) (F.center γ i) z := by
            refine le_nearMeanSq (by linarith [hρR γ, not_le.mp hfar]) h12 fun l hl => ?_
            obtain ⟨k', _, h14⟩ := exists_near_of_nearWeight_ne_zero hρ hl
            rw [hT] at h14
            have h15 := hlip.dist_le_mul (markTime z.2 l + k' * L) (F.time γ i)
            rw [NNReal.coe_one, one_mul, Real.dist_eq, hper.nat_mul k'] at h15
            rw [← hvis l] at h15
            rw [← dist_eq_norm]
            have h16 := dist_triangle (y (F.time γ i)) (z.1 l) (F.center γ i)
            rw [dist_comm (y (F.time γ i)) (z.1 l)] at h16
            linarith
          have h14 := h13.trans (hρdef ▸ hcell z hzw γ hγ i)
          have h15 := (abs_le_of_sq_le_sq' h14 (by linarith [hρR γ])).2
          linarith [not_le.mp hfar]
        rw [← dist_eq_norm]
        have h8 := dist_triangle (z.1 j) (y (F.time γ i)) (F.center γ i)
        linarith [hρR γ]
      have hcont : Continuous fun u : MarkedPoint m => ‖u.1 j - F.center γ i‖ :=
        (((continuous_apply j).comp continuous_fst).sub continuous_const).norm
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hdist)] with u hu
      refine plateau_eq_one (by linarith [hρR γ]) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      linarith
    have h2 : ∀ᶠ u : MarkedPoint m in 𝓝 z, ∀ j, ∀ γ ∈ S, ∀ i, ∀ k ∈ Finset.range 8,
        (if |markTime s₀ j + k * ∑ l, s₀ l - F.time γ i| < 2 * F.width then
          plateau (8 * F.radius γ) (‖u.1 j - F.center γ i‖ ^ 2)
        else 1) = 1 :=
      eventually_all.mpr fun j => (eventually_all_finset S).mpr fun γ hγ =>
        eventually_all.mpr fun i => (eventually_all_finset _).mpr fun k hk =>
          h1 j γ hγ i k (Finset.mem_range.mp hk)
    filter_upwards [h2] with u hu
    exact Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun γ hγ =>
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k hk => hu j γ hγ i k hk
  filter_upwards [hEone] with u hu
  rw [hu, mul_one]

/-- The weight near the places is even under the mirror of a face in a mark, if all places that
see the mark are on this face. -/
theorem CellFamily.near_mirror (F : CellFamily v L ι) (hv : AffineIndependent ℝ v) (S : Finset ι)
    (s₀ : Fin (m + 1) → ℝ) (y : MarkedPoint m) (j : Fin (m + 1)) (κ : Face)
    (h : ∀ γ ∈ S, ∀ i, ∀ k < 8,
      |markTime s₀ j + (k : ℕ) * ∑ l, s₀ l - F.time γ i| < 2 * F.width →
      bary v κ (F.center γ i) = 0) :
    F.near S s₀ (update y.1 j (faceReflect v κ (y.1 j)), y.2) = F.near S s₀ y := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun γ hγ =>
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k hk => ?_
  split_ifs with hik
  swap
  · rfl
  change plateau _ (‖update y.1 j _ a - _‖ ^ 2) = plateau _ (‖y.1 a - _‖ ^ 2)
  by_cases ha : a = j
  · subst ha
    have h1 := h γ hγ i k (Finset.mem_range.mp hk) hik
    have h2 (p : Point) : ‖faceReflect v κ p - F.center γ i‖ = ‖p - F.center γ i‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      conv_lhs => rw [← faceReflect_of_bary_eq_zero hv κ h1]
      exact (faceReflect v κ).dist_map _ _
    rw [update_self, h2]
  · rw [update_of_ne ha]

/-- The weight near the places vanishes if a mark is far from a place that sees it. -/
theorem CellFamily.near_update_eq_zero (F : CellFamily v L ι) {S : Finset ι}
    {s₀ : Fin (m + 1) → ℝ} (y : MarkedPoint m) (j : Fin (m + 1)) (p : Point) {γ : ι} (hγ : γ ∈ S)
    (i : Fin ((F.cell γ).size + 2)) {k : ℕ} (hk : k < 8)
    (hik : |markTime s₀ j + (k : ℕ) * ∑ l, s₀ l - F.time γ i| < 2 * F.width)
    (hfar : 8 * F.radius γ ≤ ‖p - F.center γ i‖) : F.near S s₀ (update y.1 j p, y.2) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero hγ
    (Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_)))
  rw [if_pos hik]
  by_contra h1
  have h2 := lt_of_plateau_ne_zero h1
  change ‖update y.1 j p j - _‖ ^ 2 < _ at h2
  rw [update_self] at h2
  have h3 : 0 ≤ 8 * F.radius γ := by linarith [F.width_le γ, F.width_pos]
  exact absurd h2 (not_lt.mpr (pow_le_pow_left₀ h3 hfar 2))

/-- **Straightening the gaps up to a mark.** If the groups of the gaps before the mark `p` move
like elements of one group, then an unfolded tuple has an element of this group whose image of the
mark `p` is as far from the first mark as the elapsed time. -/
theorem exists_dist_of_unfoldsAlong {n : ℕ} (G : ImageGroup) (f : Point ≃ᵃⁱ[ℝ] Point)
    (I : Fin (n + 1) → ImageGroup) (e : Fin (n + 1) → Point ≃ᵃⁱ[ℝ] Point) (z' : MarkedPoint n)
    (γ : ∀ l, (I l).Element) (ν : Fin (n + 1) → Point)
    (hu : UnfoldsAlong (chainMotion I e γ) ν z') (p' : Fin (n + 1))
    (hsame : ∀ l < p', ∀ g : (I l).Element, ∃ g₀ : G.Element,
      imageMotion (I l) (e l) g = imageMotion G f g₀)
    (hpos : ∀ l, 0 ≤ z'.2 l) :
    ∃ g : G.Element, dist (z'.1 0) (imageMotion G f g (z'.1 p')) = markTime z'.2 p' := by
  have hcomp (g g' : G.Element) (x : Point) :
      imageMotion G f (g * g') x = imageMotion G f g (imageMotion G f g' x) := by
    simp [imageMotion, map_mul]
  have hlin (g g' : G.Element) (x : Point) :
      (imageMotion G f (g * g')).linearIsometryEquiv x =
        (imageMotion G f g).linearIsometryEquiv
          ((imageMotion G f g').linearIsometryEquiv x) := by
    have h1 := (imageMotion G f (g * g')).map_vadd 0 x
    have h2 := (imageMotion G f g').map_vadd 0 x
    have h3 := (imageMotion G f g).map_vadd (imageMotion G f g' 0)
      ((imageMotion G f g').linearIsometryEquiv x)
    simp only [vadd_eq_add, add_zero] at h1 h2 h3
    rw [hcomp, hcomp, h2, h3] at h1
    exact (add_right_cancel h1).symm
  have hchain (q : ℕ) (hq : q ≤ (p' : ℕ)) (hqn : q < n + 1) :
      ∃ g : G.Element,
        imageMotion G f g (z'.1 ⟨q, hqn⟩) = z'.1 0 + markTime z'.2 ⟨q, hqn⟩ • ν 0 ∧
        (imageMotion G f g).linearIsometryEquiv (ν ⟨q, hqn⟩) = ν 0 := by
    induction q with
    | zero =>
      have h1 : imageMotion G f 1 = AffineIsometryEquiv.refl ℝ Point := by
        apply AffineIsometryEquiv.ext
        intro x
        simp [imageMotion, map_one]
      refine ⟨1, ?_⟩
      rw [h1, show (⟨0, hqn⟩ : Fin (n + 1)) = 0 from rfl]
      refine ⟨?_, rfl⟩
      rw [show markTime z'.2 0 = 0 from
        Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i),
        zero_smul, add_zero]
      rfl
    | succ q ih =>
      have hqn' : q < n + 1 := by omega
      obtain ⟨g, hg1, hg2⟩ := ih (by omega) hqn'
      obtain ⟨l, hl⟩ : ∃ l : Fin (n + 1), l = ⟨q, hqn'⟩ := ⟨_, rfl⟩
      rw [← hl] at hg1 hg2
      have hlp : l < p' := by
        rw [hl, Fin.lt_def]
        change q < p'
        omega
      have hl1 : l + 1 = ⟨q + 1, hqn⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt, hl]
        rw [hl, Fin.lt_def, Fin.val_last]
        change q < n
        omega
      obtain ⟨g₀, hg₀⟩ := hsame l hlp (γ l)
      obtain ⟨-, h2, h3⟩ := hu l
      rw [hl1] at h3
      change imageMotion _ _ (γ l) (z'.1 (l + 1)) - z'.1 l = z'.2 l • ν l at h2
      change (imageMotion _ _ (γ l)).linearIsometryEquiv _ = _ at h3
      rw [hg₀, hl1] at h2
      rw [hg₀] at h3
      have h4 : imageMotion G f g₀ (z'.1 ⟨q + 1, hqn⟩) = z'.1 l + z'.2 l • ν l := by
        rw [← h2]
        abel
      have h5 : markTime z'.2 ⟨q + 1, hqn⟩ = markTime z'.2 l + z'.2 l := by
        have h6 := delay_eq_next z'.2 l
        have h7 : (l : ℕ) + 1 < n + 1 := by
          rw [hl]
          exact hqn
        rw [dif_pos h7] at h6
        have h8 : (⟨l + 1, h7⟩ : Fin (n + 1)) = ⟨q + 1, hqn⟩ := by
          apply Fin.ext
          change (l : ℕ) + 1 = q + 1
          rw [hl]
        rw [h8] at h6
        linarith
      refine ⟨g * g₀, ?_, ?_⟩
      · rw [hcomp, h4, add_comm (z'.1 l)]
        have h6 := (imageMotion G f g).map_vadd (z'.1 l) (z'.2 l • ν l)
        simp only [vadd_eq_add, map_smul] at h6
        rw [h6, hg1, hg2, h5, add_smul]
        abel
      · rw [hlin, h3, hg2]
  obtain ⟨g, hg, -⟩ := hchain p' le_rfl p'.isLt
  rw [Fin.eta] at hg
  refine ⟨g, ?_⟩
  have h1 : 0 ≤ markTime z'.2 p' := Finset.sum_nonneg fun i _ => hpos i
  rw [hg, dist_self_add_right, norm_smul, (hu 0).1, mul_one, Real.norm_of_nonneg h1]

end HearingTetrahedra.Wave.ImageEvaluation
