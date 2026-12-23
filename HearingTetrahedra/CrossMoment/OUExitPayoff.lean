import HearingTetrahedra.CrossMoment.OUExitLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Vanishing of the first observed exit payoff

The normalized time interval is [0,1]. The annular inner guard is a positive
clearance from the apex and both supporting sides; the outer guard is radial.
The grid and the guard may vary together. This result controls the payoff
term, not the separately guard-dependent local Taylor constant.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace HearingTetrahedra.CrossMoment.OUExitPayoff
open OUExitLimit

/-- The historical precondition on earlier indices is part of the definition. -/
def FirstBad (n : ℕ) (g : ℝ → ℝ) (j : ℕ) : Prop :=
  g (node n j) ≤ 0 ∧ ∀ i < j, 0 < g (node n i)

/-- Zero if no exit was sampled; otherwise the price at the first bad index,
including a possible exit at index zero or at the terminal node. -/
def payoff (n : ℕ) (g U : ℝ → ℝ) : ℝ := by
  classical
  exact ∑ j ∈ Finset.range (2^n+1), if FirstBad n g j then |U (node n j)| else 0

theorem firstBad_unique {n i j : ℕ} {g : ℝ → ℝ} (hi : FirstBad n g i)
    (hj : FirstBad n g j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge hi.1) (hj.2 i h))
  · exact h
  · exact False.elim ((not_lt_of_ge hj.1) (hi.2 j h))

theorem payoff_eq_at {n j : ℕ} {g U : ℝ → ℝ} (hj : j ≤ 2^n)
    (hb : FirstBad n g j) : payoff n g U = |U (node n j)| := by
  classical
  unfold payoff
  rw [Finset.sum_eq_single j]
  · simp [hb]
  · intro k _ hkj
    have hk : ¬ FirstBad n g k := fun h => hkj (firstBad_unique h hb)
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem payoff_nonneg (n : ℕ) (g U : ℝ → ℝ) : 0 ≤ payoff n g U := by
  classical
  unfold payoff
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | apply abs_nonneg | exact le_rfl

theorem payoff_le {n : ℕ} {g U : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hprice : ∀ j ≤ 2^n, FirstBad n g j → |U (node n j)| ≤ B) : payoff n g U ≤ B := by
  classical
  by_cases h : ∃ j ≤ 2^n, FirstBad n g j
  · obtain ⟨j,hj,hb⟩ := h
    rw [payoff_eq_at hj hb]
    exact hprice j hj hb
  · have hz : payoff n g U = 0 := by
      unfold payoff
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hb : ¬ FirstBad n g j := fun hb => h ⟨j,by omega,hb⟩
      simp [hb]
    simpa [hz] using hB

/-- On a fixed compact path, vanishing on the zero set is enough. This gives
real uniform smallness also on the outside of the wedge, not just at contact. -/
theorem thin_payoff (d U : ℝ → ℝ) (hd : ContinuousOn d (Icc 0 1))
    (hU : ContinuousOn U (Icc 0 1)) (hz : ∀ s ∈ Icc (0:ℝ) 1, d s = 0 → U s = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, |d s| < δ → |U s| < ε := by
  let I := Icc (0:ℝ) 1
  let K : Set I := {s | ε ≤ |U (s:ℝ)|}
  have hclosed : IsClosed K := isClosed_le continuous_const hU.domRestrict.abs
  classical
  by_cases hK : K.Nonempty
  · obtain ⟨s,hs,hmin⟩ := hclosed.isCompact.exists_isMinOn hK hd.domRestrict.abs.continuousOn
    have hpay : ε ≤ |U (s:ℝ)| := hs
    have hpos : 0 < |d (s:ℝ)| := abs_pos.mpr fun e => by
      rw [hz s s.property e, abs_zero] at hpay
      linarith
    refine ⟨_,hpos,fun t ht hh => ?_⟩
    by_contra! hbad
    exact (not_le_of_gt hh) ((isMinOn_iff.mp hmin) (⟨t,ht⟩:I) hbad)
  · exact ⟨1,by norm_num,fun t ht _ => lt_of_not_ge fun e => hK ⟨⟨t,ht⟩,e⟩⟩

/-- Signed depth can be the minimum of the radius and both inward face
coordinates; then one positive clearance enforces all three guards. -/
def wall (d rad : ℝ → ℝ) (r R : ℝ) (t : ℝ) := min (d t-r) (R-rad t)

/-- Arbitrary shrinking inner clearances and receding outer radii are allowed
in the boundary payoff. The mesh is the dyadic mesh. -/
theorem payoff_tendsto_zero (d rad U : ℝ → ℝ)
    (hd : ContinuousOn d (Icc 0 1)) (hr : ContinuousOn rad (Icc 0 1))
    (hU : ContinuousOn U (Icc 0 1)) (hs : 0 < d 0)
    (hz : ∀ s ∈ Icc (0:ℝ) 1, d s = 0 → U s = 0)
    (r R : ℕ → ℝ) (hsmall : Tendsto r atTop (𝓝 0)) (hlarge : Tendsto R atTop atTop) :
    Tendsto (fun n => payoff n (wall d rad (r n) (R n)) U) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hthin⟩ := thin_payoff d U hd hU hz (half_pos hε)
  have hthird : 0 < δ/3 := by linarith
  obtain ⟨η,hη,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hd) (δ/3) hthird
  obtain ⟨N,hN⟩ := width_lt_eventually hη
  have hmesh : ∀ᶠ n : ℕ in atTop, width n < η := eventually_atTop.2 ⟨N,hN⟩
  have hcut : ∀ᶠ n : ℕ in atTop, |r n| < δ/3 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hsmall (δ/3) hthird)
  have hstart : ∀ᶠ n : ℕ in atTop, r n < d 0 := hsmall.eventually (gt_mem_nhds hs)
  obtain ⟨L,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hr
  have hout : ∀ᶠ n : ℕ in atTop, rad L < R n :=
    ((tendsto_atTop.1 hlarge) (rad L+1)).mono fun _ h => by linarith
  filter_upwards [hmesh,hcut,hstart,hout] with n hn hcut' hstart' hout'
  let G := wall d rad (r n) (R n)
  have hor (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : rad t < R n :=
    ((isMaxOn_iff.mp hmax) t ht).trans_lt hout'
  have hbound : payoff n G U ≤ ε/2 := by
    apply payoff_le (half_pos hε).le
    intro k hk hb
    cases k with
    | zero =>
      have hw0 : 0 < G (node n 0) := by
        have hh := hor 0 (by constructor <;> norm_num)
        simpa [G,wall,node,lt_min_iff] using (show 0 < min (d 0-r n) (R n-rad 0) from
          lt_min_iff.mpr ⟨sub_pos.mpr hstart',sub_pos.mpr hh⟩)
      exact False.elim ((not_lt_of_ge hb.1) hw0)
    | succ j =>
      have hj : j ≤ 2^n := by omega
      have hprev := hb.2 j (Nat.lt_succ_self j)
      change 0 < min (d (node n j)-r n) (R n-rad (node n j)) at hprev
      have hin := (lt_min_iff.mp hprev).1
      have hnext : d (node n (j+1)) ≤ r n := by
        by_contra! hh
        exact (not_lt_of_ge hb.1) (lt_min_iff.mpr
          ⟨sub_pos.mpr hh,sub_pos.mpr (hor _ (node_mem n (j+1) hk))⟩)
      have hs' : node n (j+1)-node n j = width n := by simp [node,width,add_div]
      have hw : 0 ≤ width n := by unfold width; positivity
      have hnear : dist (node n (j+1)) (node n j) < η := by rw [Real.dist_eq,hs',abs_of_nonneg hw]; exact hn
      have hinc := huc _ (node_mem n (j+1) hk) _ (node_mem n j hj) hnear
      rw [Real.dist_eq,abs_lt] at hinc
      have hrr := abs_lt.mp hcut'
      have hh : |d (node n (j+1))| < δ := abs_lt.mpr ⟨by linarith [hinc.1,hrr.1],by linarith [hrr.2]⟩
      exact (hthin _ (node_mem n (j+1) hk) hh).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (payoff_nonneg _ _ _)]
  change payoff n G U < ε
  linarith

theorem payoff_mono {n : ℕ} (g U V : ℝ → ℝ)
    (h : ∀ j ≤ 2^n, |V (node n j)| ≤ |U (node n j)|) :
    payoff n g V ≤ payoff n g U := by
  apply payoff_le (payoff_nonneg _ _ _)
  intro j hj hb
  rw [payoff_eq_at hj hb]
  exact h j hj

/-- All finite-step stopping and payoff tests are measurable; no measurable
choice of an unbounded first-exit time is needed. -/
theorem measurable_payoff {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (g U : Ω → ℝ → ℝ) (hg : ∀ j, Measurable fun ω => g ω (node n j))
    (hU : ∀ j, Measurable fun ω => U ω (node n j)) :
    Measurable fun ω => payoff n (g ω) (U ω) := by
  classical
  have hB (j : ℕ) : MeasurableSet {ω | FirstBad n (g ω) j} := by
    have hpre : MeasurableSet {ω | ∀ i < j, 0 < g ω (node n i)} := by
      have he : {ω | ∀ i < j, 0 < g ω (node n i)} =
          ⋂ i : ℕ, {ω | i < j → 0 < g ω (node n i)} := by ext ω; simp
      rw [he]
      apply MeasurableSet.iInter
      intro i
      by_cases hi : i < j
      · simpa [hi] using (measurableSet_lt measurable_const (hg i))
      · simp [hi]
    exact (measurableSet_le (hg j) measurable_const).inter hpre
  unfold payoff
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (hB j) (continuous_abs.measurable.comp (hU j)) measurable_const

/-- Dominated convergence of the first-hit outside payoff, including
moving bounded cutoff extensions V_n satisfying |V_n|≤|U|. Only a single
physical path supremum moment is used. -/
theorem stopped_exit_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d rad U : Ω → ℝ → ℝ) (V : ℕ → Ω → ℝ → ℝ) (r R : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hmeasD : ∀ n j, Measurable fun ω => d ω (node n j))
    (hmeasR : ∀ n j, Measurable fun ω => rad ω (node n j))
    (hmeasV : ∀ n j, Measurable fun ω => V n ω (node n j))
    (hpath : ∀ᵐ ω ∂μ, ContinuousOn (d ω) (Icc 0 1) ∧
      ContinuousOn (rad ω) (Icc 0 1) ∧ ContinuousOn (U ω) (Icc 0 1) ∧
      0 < d ω 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, d ω t = 0 → U ω t = 0)
    (hclip : ∀ᵐ ω ∂μ, ∀ n j, j ≤ 2^n → |V n ω (node n j)| ≤ |U ω (node n j)|)
    (M : Ω → ℝ) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsup : ∀ᵐ ω ∂μ, ∀ n j, j ≤ 2^n → 0 ≤ rad ω (node n j) ∧ rad ω (node n j) ≤ M ω)
    (hpoly : ∀ᵐ ω ∂μ, ∀ n j, j ≤ 2^n → |U ω (node n j)| ≤ C*(1+rad ω (node n j))^p)
    (hI : Integrable (fun ω => (1+M ω)^p) μ) :
    Tendsto (fun n => ∫ ω, payoff n (wall (d ω) (rad ω) (r n) (R n)) (V n ω) ∂μ) atTop (𝓝 0) := by
  classical
  let G := fun n ω => wall (d ω) (rad ω) (r n) (R n)
  let F := fun n ω => payoff n (G n ω) (V n ω)
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_payoff n (G n) (V n) (fun j => ((hmeasD n j).sub measurable_const).min
      (measurable_const.sub (hmeasR n j))) (hmeasV n)
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ C*(1+M ω)^p := by
    filter_upwards [hsup,hpoly,hclip] with ω hs hp hc
    have hsub (j : ℕ) (hj : j ≤ 2^n) : |U ω (node n j)| ≤ C*(1+M ω)^p := by
      obtain ⟨h0,hm⟩ := hs n j hj
      exact (hp n j hj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hm) p) hC)
    have hB : 0 ≤ C*(1+M ω)^p := (abs_nonneg _).trans (hsub 0 (Nat.zero_le _))
    rw [Real.norm_eq_abs,abs_of_nonneg (payoff_nonneg _ _ _)]
    exact payoff_le hB fun j hj _ => (hc n j hj).trans (hsub j hj)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hpath,hclip] with ω h hc
    obtain ⟨hd,hrad,hu,h0,hz⟩ := h
    exact squeeze_zero (fun n => payoff_nonneg n _ _) (fun n => payoff_mono (G n ω) _ _ (hc n))
      (payoff_tendsto_zero (d ω) (rad ω) (U ω) hd hrad hu h0 hz r R hr hR)
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (0:ℝ))
    (fun ω => C*(1+M ω)^p) (fun n => (hF n).aestronglyMeasurable) (hI.const_mul C) hdom hlim
  simpa [F,G] using ht

/-- The finite sum cannot silently lose a rejection. -/
theorem first_of_rejection {n : ℕ} {g : ℝ → ℝ}
    (hit : ∃ j ≤ 2^n, g (node n j) ≤ 0) : ∃ j ≤ 2^n, FirstBad n g j := by
  classical
  have hj := Nat.find_spec hit
  refine ⟨Nat.find hit,hj.1,hj.2,?_⟩
  intro k hk
  apply lt_of_not_ge
  intro h
  exact Nat.find_min hit hk ⟨(le_of_lt hk).trans hj.1,h⟩

end HearingTetrahedra.CrossMoment.OUExitPayoff
