import HearingTetrahedra.CrossMoment.OUGridFlatten
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUGridMarks
open OUGridFlatten OUWarpedGrid OUBridgeGauge OUBridge

theorem interior (n : ℕ) {s r v : ℝ} (h : s<r) (hv : v ∈ marks n s r) : v ∈ Ioo s r := by
  induction n generalizing s r with
  | zero => simp [marks] at hv
  | succ n ih =>
    let m := (s+r)/2
    have hL : s<m := by dsimp [m]; linarith
    have hR : m<r := by dsimp [m]; linarith
    change v ∈ marks n s m ++ m::marks n m r at hv
    simp only [List.mem_append,List.mem_cons] at hv
    rcases hv with hl | he | hr
    · exact ⟨(ih hL hl).1,((ih hL hl).2).trans hR⟩
    · subst v; exact ⟨hL,hR⟩
    · exact ⟨hL.trans (ih hR hr).1,(ih hR hr).2⟩

theorem ordered (n : ℕ) {s r : ℝ} (h : s<r) : (marks n s r).Pairwise (· < ·) := by
  induction n generalizing s r with
  | zero => simp [marks]
  | succ n ih =>
    let m := (s+r)/2
    have hL : s<m := by dsimp [m]; linarith
    have hR : m<r := by dsimp [m]; linarith
    change (marks n s m ++ m::marks n m r).Pairwise (· < ·)
    apply List.pairwise_append.mpr
    refine ⟨ih hL,List.pairwise_cons.mpr ⟨fun u hu ↦ (interior n hR hu).1,ih hR⟩,?_⟩
    intro u hu v hv
    have hum := (interior n hL hu).2
    rcases List.mem_cons.mp hv with he | hv'
    · simpa only [he] using hum
    · exact hum.trans (interior n hR hv').1

theorem nested (n : ℕ) (s r : ℝ) {v : ℝ} (hv : v ∈ marks n s r) : v ∈ marks (n+1) s r := by
  induction n generalizing s r with
  | zero => simp [marks] at hv
  | succ n ih =>
    let m := (s+r)/2
    change v ∈ marks n s m ++ m::marks n m r at hv
    change v ∈ marks (n+1) s m ++ m::marks (n+1) m r
    simp only [List.mem_append,List.mem_cons] at hv ⊢
    rcases hv with hl | he | hr
    · exact Or.inl (ih s m hl)
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (ih m r hr))

theorem near (n : ℕ) {s r t : ℝ} (h : s<r) (ht : t∈Icc s r) :
    ∃ u ∈ marks (n+1) s r, |u-t| ≤ (r-s)/(2:ℝ)^n := by
  induction n generalizing s r with
  | zero =>
    refine ⟨(s+r)/2,by simp [marks],?_⟩
    simp only [pow_zero,div_one]
    exact abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  | succ n ih =>
    let m := (s+r)/2
    have hL : s<m := by dsimp [m]; linarith
    have hR : m<r := by dsimp [m]; linarith
    by_cases hm : t≤m
    · obtain ⟨u,hu,hd⟩ := ih hL ⟨ht.1,hm⟩
      refine ⟨u,List.mem_append_left _ hu,hd.trans_eq ?_⟩
      dsimp [m]; rw [pow_succ]; field_simp; ring
    · obtain ⟨u,hu,hd⟩ := ih hR ⟨(lt_of_not_ge hm).le,ht.2⟩
      refine ⟨u,List.mem_append_right _ (List.mem_cons_of_mem _ hu),hd.trans_eq ?_⟩
      dsimp [m]; rw [pow_succ]; field_simp; ring

theorem approximants {s r t : ℝ} (h : s<r) (ht : t∈Icc s r) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ marks (n+1) s r) ∧ Tendsto u atTop (𝓝 t) := by
  choose u hu hb using (fun n ↦ near n h ht)
  refine ⟨u,hu,Metric.tendsto_nhds.mpr ?_⟩
  have hz : Tendsto (fun n : ℕ ↦ (r-s)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,← inv_pow,mul_zero] using
      (show Tendsto (fun n : ℕ ↦ (r-s)*((2:ℝ)⁻¹)^n) atTop (𝓝 ((r-s)*0)) from
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  intro ε hε
  filter_upwards [(tendsto_order.mp hz).2 ε hε] with n hn
  simpa only [Real.dist_eq] using (hb n).trans_lt hn

private theorem exp_bounds {T t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    1 ≤ Real.exp t ∧ Real.exp t ≤ Real.exp T :=
  ⟨Real.one_le_exp ht.1,Real.exp_le_exp.mpr ht.2⟩

theorem elapsed_continuousOn {T : ℝ} (hT : 0<T) : ContinuousOn (elapsed T) (Icc 0 T) := by
  let c := Real.exp T
  have hc : 1<c := Real.one_lt_exp_iff.mpr hT
  have cf : Continuous (fun s : ℝ ↦ fraction c (Real.exp s)) := by
    unfold fraction
    fun_prop
  have cd : Continuous (fun s : ℝ ↦ scale c (fraction c (Real.exp s))) := by
    unfold scale
    exact (continuous_const.sub cf).add (continuous_const.mul cf)
  change ContinuousOn (fun s : ℝ ↦ loopTime c *
    ((c*fraction c (Real.exp s))/scale c (fraction c (Real.exp s)))) _
  refine continuousOn_const.mul ((continuous_const.mul cf).continuousOn.div cd.continuousOn ?_)
  intro s hs
  exact (scale_pos (zero_lt_one.trans hc)
    (fraction_mem hc (exp_bounds hs).1 (exp_bounds hs).2)).ne'

theorem elapsed_strictMonoOn {T : ℝ} (hT : 0<T) : StrictMonoOn (elapsed T) (Icc 0 T) := by
  let c := Real.exp T
  have hc : 1<c := Real.one_lt_exp_iff.mpr hT
  have c0 := zero_lt_one.trans hc
  have den : 0<c^2-1 := by nlinarith [mul_pos (sub_pos.mpr hc) (show 0<c+1 by linarith)]
  intro s hs r hr hsr
  have hE : Real.exp s < Real.exp r := Real.exp_lt_exp.mpr hsr
  have hf : fraction c (Real.exp s) < fraction c (Real.exp r) := by
    apply (div_lt_div_iff_of_pos_right den).2
    nlinarith [mul_pos (sub_pos.mpr hE) (add_pos (Real.exp_pos s) (Real.exp_pos r))]
  exact mul_lt_mul_of_pos_left (clock_strictMonoOn c0
    (fraction_mem hc (exp_bounds hs).1 (exp_bounds hs).2)
    (fraction_mem hc (exp_bounds hr).1 (exp_bounds hr).2) hf) (div_pos (brownTime_pos hc) c0)

theorem elapsed_ends {T : ℝ} (hT : 0<T) : elapsed T 0=0 ∧ elapsed T T=Real.sinh T := by
  have p := endpoints (Real.one_lt_exp_iff.mpr hT) (0 : OUGaussianKernel.Plane)
  exact ⟨by simpa only [elapsed,Real.exp_zero] using p.2.2.1,
    p.2.2.2.1.trans (loopTime_exp T)⟩

theorem elapsed_surj {T : ℝ} (hT : 0<T) : SurjOn (elapsed T) (Icc 0 T) (Icc 0 (Real.sinh T)) := by
  unfold SurjOn
  simpa only [(elapsed_ends hT).1,(elapsed_ends hT).2] using
    intermediate_value_Icc hT.le (elapsed_continuousOn hT)

theorem elapsed_maps {T : ℝ} (hT : 0<T) : MapsTo (elapsed T) (Icc 0 T) (Icc 0 (Real.sinh T)) := by
  intro s hs
  have M := (elapsed_strictMonoOn hT).monotoneOn
  simpa only [(elapsed_ends hT).1,(elapsed_ends hT).2,Set.mem_Icc] using
    And.intro (M ⟨le_rfl,hT.le⟩ hs hs.1) (M hs ⟨hT.le,le_rfl⟩ hs.2)

theorem elapsed_approximants {T t : ℝ} (hT : 0<T) (ht : t∈Icc 0 (Real.sinh T)) :
    ∃ u : ℕ → ℝ, (∀ n, u n∈marks (n+1) 0 T) ∧
      Tendsto (fun n ↦ elapsed T (u n)) atTop (𝓝 t) := by
  obtain ⟨s,hs,rfl⟩ := elapsed_surj hT ht
  obtain ⟨u,hu,hlim⟩ := approximants hT hs
  have hw : Tendsto u atTop (𝓝[Icc 0 T] s) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall (fun n ↦ let hi := interior (n+1) hT (hu n); ⟨hi.1.le,hi.2.le⟩)⟩
  exact ⟨u,hu,((elapsed_continuousOn hT) s hs).tendsto.comp hw⟩

/-- Dense sampling determines closed tests, not generally open tests. -/
theorem closed_samples_iff {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) {T : ℝ} (hT : 0<T) {p : ℝ → X}
    (hp : ContinuousOn p (Icc 0 (Real.sinh T))) :
    (∀ n u, u∈marks n 0 T → p (elapsed T u) ∈ C) ↔ ∀ t∈Icc 0 (Real.sinh T), p t∈C := by
  constructor
  · intro h t ht
    obtain ⟨u,hu,hlim⟩ := elapsed_approximants hT ht
    have hm (n : ℕ) : elapsed T (u n)∈Icc 0 (Real.sinh T) := by
      have hi := interior (n+1) hT (hu n)
      exact elapsed_maps hT ⟨hi.1.le,hi.2.le⟩
    have hw := tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hm⟩
    exact hC.mem_of_tendsto ((hp t ht).tendsto.comp hw)
      (Eventually.of_forall (fun n ↦ h (n+1) _ (hu n)))
  · intro h n u hu
    have hi := interior n hT hu
    exact h _ (elapsed_maps hT ⟨hi.1.le,hi.2.le⟩)

end HearingTetrahedra.CrossMoment.OUGridMarks
