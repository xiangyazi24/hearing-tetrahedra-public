import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A compact connected curve with a boundary point is a closed arc

A compact connected Hausdorff space each of whose points has a chart parametrized by
`(-1, 1)` or by `[0, 1)`, with at least one chart of the second kind centred at `x₀`, is
the image of an injective path on a closed interval which starts at `x₀`. -/

open Set Filter
open scoped Topology

namespace HearingTetrahedra.Wave.OrbitCover

variable {X : Type*} [TopologicalSpace X]

/-- A parametrization of an open piece of `X` by the set `J` of reals. -/
structure ArcChart (J : Set ℝ) (φ : ℝ → X) : Prop where
  cont : ContinuousOn φ J
  inj : InjOn φ J
  isOpen : ∀ U : Set ℝ, IsOpen U → IsOpen (φ '' (U ∩ J))

/-- The two chart domains. -/
def ArcDomain (J : Set ℝ) : Prop := J = Ioo (-1) 1 ∨ J = Ico 0 1

private theorem ordConnected_domain {J : Set ℝ} (hJ : ArcDomain J) : J.OrdConnected := by
  rcases hJ with rfl | rfl
  · exact ordConnected_Ioo
  · exact ordConnected_Ico

/-- A half open arc from `x₀`. -/
private def HalfArc (x₀ : X) (A : Set X) : Prop :=
  ∃ (e : ℝ) (α : ℝ → X), 0 < e ∧ ArcChart (Ico 0 e) α ∧ α '' Ico 0 e = A ∧ α 0 = x₀

/-- A closed arc from `x₀` which is all of `X`. -/
private def FullArc (x₀ : X) : Prop :=
  ∃ (w : ℝ) (g : ℝ → X), 0 < w ∧ ContinuousOn g (Icc 0 w) ∧ InjOn g (Icc 0 w) ∧
    g 0 = x₀ ∧ g '' Icc 0 w = univ

/-- Points of a chart close to its limit in an arc are the points of the arc close to its
end. This is the case of an exit on the right. -/
private theorem exit_right [T2Space X] {J : Set ℝ} {φ α : ℝ → X} {e t a : ℝ}
    (hφ : ArcChart J φ) (hα : ArcChart (Ico 0 e) α) (hta : t < a) (hIcc : Icc t a ⊆ J)
    (hin : ∀ s ∈ Ico t a, φ s ∈ α '' Ico 0 e) (hout : φ a ∉ α '' Ico 0 e) :
    ∃ h : ℝ → ℝ, (∀ s ∈ Ico t a, h s ∈ Ico 0 e ∧ α (h s) = φ s) ∧ StrictMonoOn h (Ico t a) ∧
      ContinuousOn h (Ico t a) ∧ Tendsto h (𝓝[<] a) (𝓝 e) := by
  classical
  let h : ℝ → ℝ := fun s => if hs : φ s ∈ α '' Ico 0 e then hs.choose else 0
  have hh : ∀ s ∈ Ico t a, h s ∈ Ico 0 e ∧ α (h s) = φ s := fun s hs => by
    simp only [h, dif_pos (hin s hs)]
    exact (hin s hs).choose_spec
  have hsub : Ico t a ⊆ J := Ico_subset_Icc_self.trans hIcc
  have haJ : a ∈ J := hIcc ⟨hta.le, le_rfl⟩
  -- continuity from the openness of `α`
  have hcont : ContinuousOn h (Ico t a) := by
    intro s hs
    rw [ContinuousWithinAt, tendsto_nhds]
    intro U hU hsU
    have hV := hα.isOpen U hU
    have hmem : φ s ∈ α '' (U ∩ Ico 0 e) := ⟨h s, ⟨hsU, (hh s hs).1⟩, (hh s hs).2⟩
    have h1 : φ ⁻¹' (α '' (U ∩ Ico 0 e)) ∈ 𝓝[Ico t a] s :=
      ((hφ.cont s (hsub hs)).mono hsub).preimage_mem_nhdsWithin (hV.mem_nhds hmem)
    filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
    obtain ⟨u, ⟨huU, hu⟩, hur⟩ := hr
    have : h r = u := hα.inj (hh r hr').1 hu ((hh r hr').2.trans hur.symm)
    change h r ∈ U
    rwa [this]
  have hinj : InjOn h (Ico t a) := fun s hs r hr hsr =>
    hφ.inj (hsub hs) (hsub hr) (by rw [← (hh s hs).2, ← (hh r hr).2, hsr])
  -- the only possible limit at the exit is the end of the arc
  have hlim : ∀ L ∈ Ico 0 e, ¬ Tendsto h (𝓝[<] a) (𝓝 L) := by
    intro L hL hT
    have h1 : Tendsto (fun s => α (h s)) (𝓝[<] a) (𝓝 (α L)) := by
      have hTe : Tendsto h (𝓝[<] a) (𝓝[Ico 0 e] L) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hT, ?_⟩
        filter_upwards [Ico_mem_nhdsLT hta] with s hs
        exact (hh s hs).1
      exact (hα.cont L hL).tendsto.comp hTe
    have h2 : Tendsto (fun s => α (h s)) (𝓝[<] a) (𝓝 (φ a)) := by
      have hTe : Tendsto (fun s : ℝ => s) (𝓝[<] a) (𝓝[J] a) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ico_mem_nhdsLT hta] with s hs
        exact hsub hs
      refine ((hφ.cont a haJ).tendsto.comp hTe).congr' ?_
      filter_upwards [Ico_mem_nhdsLT hta] with s hs
      exact (hh s hs).2.symm
    exact hout ⟨L, hL, tendsto_nhds_unique h1 h2⟩
  have htmem : t ∈ Ico t a := ⟨le_rfl, hta⟩
  -- monotonicity
  have hmono : StrictMonoOn h (Ico t a) := by
    have hcases : StrictMonoOn h (Ico t a) ∨ StrictAntiOn h (Ico t a) := by
      set r₀ := (t + a) / 2 with hr₀
      have ht0 : t < r₀ := by linarith
      have h0a : r₀ < a := by linarith
      have hIr : ∀ r, t ≤ r → r < a → StrictMonoOn h (Icc t r) ∨ StrictAntiOn h (Icc t r) :=
        fun r hr hra => (hcont.mono (Icc_subset_Ico_right hra)).strictMonoOn_of_injOn_Icc' hr
          (hinj.mono (Icc_subset_Ico_right hra))
      have hm : ∀ s ∈ Ico t a, ∀ u ∈ Ico t a, max (max s u) r₀ < a ∧ t ≤ max (max s u) r₀ ∧
          s ∈ Icc t (max (max s u) r₀) ∧ u ∈ Icc t (max (max s u) r₀) ∧
          r₀ ∈ Icc t (max (max s u) r₀) := fun s hs u hu =>
        ⟨max_lt (max_lt hs.2 hu.2) h0a, ht0.le.trans (le_max_right _ _),
          ⟨hs.1, (le_max_left _ _).trans (le_max_left _ _)⟩,
          ⟨hu.1, (le_max_right _ _).trans (le_max_left _ _)⟩, ht0.le, le_max_right _ _⟩
      have htt : ∀ r, t ≤ r → t ∈ Icc t r := fun r hr => ⟨le_rfl, hr⟩
      rcases hIr r₀ ht0.le h0a with h1 | h1
      · have h2 : h t < h r₀ := h1 (htt _ ht0.le) ⟨ht0.le, le_rfl⟩ ht0
        refine Or.inl fun s hs u hu hsu => ?_
        obtain ⟨c1, c2, c3, c4, c5⟩ := hm s hs u hu
        rcases hIr _ c2 c1 with h3 | h3
        · exact h3 c3 c4 hsu
        · exact absurd (h3 (htt _ c2) c5 ht0) h2.not_gt
      · have h2 : h r₀ < h t := h1 (htt _ ht0.le) ⟨ht0.le, le_rfl⟩ ht0
        refine Or.inr fun s hs u hu hsu => ?_
        obtain ⟨c1, c2, c3, c4, c5⟩ := hm s hs u hu
        rcases hIr _ c2 c1 with h3 | h3
        · exact absurd (h3 (htt _ c2) c5 ht0) h2.not_gt
        · exact h3 c3 c4 hsu
    rcases hcases with h' | h'
    · exact h'
    · exfalso
      have hbdd : BddBelow (h '' Ico t a) := ⟨0, by
        rintro _ ⟨s, hs, rfl⟩
        exact (hh s hs).1.1⟩
      have hne : (h '' Ico t a).Nonempty := ⟨h t, t, htmem, rfl⟩
      have hT : Tendsto h (𝓝[<] a) (𝓝 (sInf (h '' Ico t a))) := by
        refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
        · filter_upwards [Ico_mem_nhdsLT hta] with s hs
          exact hl.trans_le (csInf_le hbdd ⟨s, hs, rfl⟩)
        · obtain ⟨_, ⟨r, hr, rfl⟩, hru⟩ := exists_lt_of_csInf_lt hne hu
          filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
          exact (h' hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1).trans hru
      refine hlim _ ⟨le_csInf hne ?_, (csInf_le hbdd ⟨t, htmem, rfl⟩).trans_lt (hh t htmem).1.2⟩ hT
      rintro _ ⟨s, hs, rfl⟩
      exact (hh s hs).1.1
  refine ⟨h, hh, hmono, hcont, ?_⟩
  have hbdd : BddAbove (h '' Ico t a) := ⟨e, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hh s hs).1.2.le⟩
  have hne : (h '' Ico t a).Nonempty := ⟨h t, t, htmem, rfl⟩
  have hT : Tendsto h (𝓝[<] a) (𝓝 (sSup (h '' Ico t a))) := by
    refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, hrl⟩ := exists_lt_of_lt_csSup hne hl
      filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
      exact hrl.trans (hmono hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1)
    · filter_upwards [Ico_mem_nhdsLT hta] with s hs
      exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans_lt hu
  have hle : sSup (h '' Ico t a) ≤ e := csSup_le hne (by
    rintro _ ⟨s, hs, rfl⟩
    exact (hh s hs).1.2.le)
  rcases hle.eq_or_lt with heq | hlt
  · rwa [heq] at hT
  · exact absurd hT (hlim _ ⟨(hh t htmem).1.1.trans (le_csSup hbdd ⟨t, htmem, rfl⟩), hlt⟩)

/-- An increasing continuous function with limit `e` takes all values between its initial
value and `e`. -/
private theorem image_of_exit {h : ℝ → ℝ} {t a e : ℝ} (hta : t < a)
    (hc : ContinuousOn h (Ico t a)) (hT : Tendsto h (𝓝[<] a) (𝓝 e)) {u : ℝ}
    (hu : u ∈ Ico (h t) e) : ∃ s ∈ Ico t a, h s = u := by
  have h1 : ∀ᶠ s in 𝓝[<] a, u < h s := (tendsto_order.mp hT).1 u hu.2
  obtain ⟨r, hr, hr'⟩ := (h1.and (Ico_mem_nhdsLT hta)).exists
  have h2 := intermediate_value_Icc hr'.1 (hc.mono (Icc_subset_Ico_right hr'.2))
  obtain ⟨s, hs, hsu⟩ := h2 ⟨hu.1, hr.le⟩
  exact ⟨s, ⟨hs.1, hs.2.trans_lt hr'.2⟩, hsu⟩

/-- Extend a half open arc by the part of a chart beyond its exit. -/
private theorem extend [T2Space X] {x₀ : X} {J : Set ℝ} {φ α : ℝ → X} {e t a b : ℝ}
    (he : 0 < e) (hφ : ArcChart J φ) (hα : ArcChart (Ico 0 e) α) (h0 : α 0 = x₀)
    (hta : t < a) (hab : a < b) (hIco : Ico t b ⊆ J)
    (hin : ∀ s ∈ Ico t a, φ s ∈ α '' Ico 0 e) (hout : ∀ s ∈ Ico a b, φ s ∉ α '' Ico 0 e) :
    HalfArc x₀ (α '' Ico 0 e ∪ φ '' Ico a b) := by
  have hIcc : Icc t a ⊆ J := (Icc_subset_Ico_right hab).trans hIco
  obtain ⟨h, hh, hmono, hc, hT⟩ := exit_right hφ hα hta hIcc hin (hout a ⟨le_rfl, hab⟩)
  set γ : ℝ → X := fun s => if s < e then α s else φ (a + (s - e)) with hγ
  have hγ1 : ∀ s < e, γ s = α s := fun s hs => if_pos hs
  have hγ2 : ∀ s, e ≤ s → γ s = φ (a + (s - e)) := fun s hs => if_neg (not_lt.mpr hs)
  have haJ : a ∈ J := hIco ⟨hta.le, hab⟩
  -- the arc tends to the exit point
  have hatmost : ∀ V : Set X, IsOpen V → φ a ∈ V → ∃ δ > 0, ∀ u ∈ Ioo (e - δ) e, α u ∈ V := by
    intro V hV haV
    have h1 : ∀ᶠ s in 𝓝[<] a, φ s ∈ V := by
      have hTe : Tendsto (fun s : ℝ => s) (𝓝[<] a) (𝓝[J] a) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ico_mem_nhdsLT hta] with s hs
        exact hIcc (Ico_subset_Icc_self hs)
      exact ((hφ.cont a haJ).tendsto.comp hTe).eventually (hV.mem_nhds haV)
    obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hta).mp h1
    have hr : max l t < a := max_lt hl hta
    set r := (max l t + a) / 2 with hr'
    have hrmem : r ∈ Ico t a := ⟨by linarith [le_max_right l t], by linarith⟩
    refine ⟨e - h r, sub_pos.mpr (hh r hrmem).1.2, fun u hu => ?_⟩
    rw [sub_sub_cancel] at hu
    have hrt : t ≤ r := hrmem.1
    have hu' : u ∈ Ico (h t) e := ⟨(hmono.monotoneOn ⟨le_rfl, hta⟩ hrmem hrt).trans hu.1.le, hu.2⟩
    obtain ⟨s, hs, hsu⟩ := image_of_exit hta hc hT hu'
    have hrs : r < s := by
      by_contra hcon
      exact (hsu ▸ hu.1).not_ge (hmono.monotoneOn hs hrmem (not_lt.mp hcon))
    rw [← hsu, (hh s hs).2]
    exact hl' ⟨by linarith [le_max_left l t], hs.2⟩
  have hbe : e < e + (b - a) := by linarith
  refine ⟨e + (b - a), γ, by linarith, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- continuity
    intro s hs
    rcases lt_trichotomy s e with hse | hse | hse
    · have h1 : ContinuousWithinAt α (Ico 0 e) s := hα.cont s ⟨hs.1, hse⟩
      have h2 : ContinuousWithinAt γ (Ico 0 e) s :=
        h1.congr (fun u hu => hγ1 u hu.2) (hγ1 s hse)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hse)]
        with u hu hu'
      exact ⟨hu.1, hu'⟩
    · subst s
      rw [ContinuousWithinAt, tendsto_nhds]
      intro V hV hsV
      rw [hγ2 e le_rfl, sub_self, add_zero] at hsV
      obtain ⟨δ, hδ, h1⟩ := hatmost V hV hsV
      have h2 : ∀ᶠ r in 𝓝[J] a, φ r ∈ V := (hφ.cont a haJ).tendsto.eventually (hV.mem_nhds hsV)
      obtain ⟨W, hW, haW, h3⟩ := mem_nhdsWithin.mp h2
      obtain ⟨η, hη, h4⟩ := Metric.isOpen_iff.mp hW a haW
      have hm : 0 < min δ (min η (b - a)) := lt_min hδ (lt_min hη (sub_pos.mpr hab))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
        (show e - min δ (min η (b - a)) < e by linarith)
        (show e < e + min δ (min η (b - a)) by linarith))] with u hu
      change γ u ∈ V
      have hm1 := min_le_left δ (min η (b - a))
      have hm2 := (min_le_right δ (min η (b - a))).trans (min_le_left _ _)
      have hm3 := (min_le_right δ (min η (b - a))).trans (min_le_right _ _)
      rcases lt_or_ge u e with hue | hue
      · rw [hγ1 u hue]
        exact h1 u ⟨by linarith [hu.1], hue⟩
      · rw [hγ2 u hue]
        refine h3 ⟨h4 ?_, hIco ⟨by linarith, by linarith [hu.2]⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.2]
    · have hsmem : a + (s - e) ∈ Ico t b := ⟨by linarith, by linarith [hs.2]⟩
      have h1 : ContinuousWithinAt (fun u => φ (a + (u - e))) (Ioo e (e + (b - a))) s := by
        refine (hφ.cont _ (hIco hsmem)).comp (f := fun u => a + (u - e))
          (by fun_prop) (fun u hu => hIco ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have h2 : ContinuousWithinAt γ (Ioo e (e + (b - a))) s :=
        h1.congr (fun u hu => hγ2 u hu.1.le) (hγ2 s hse.le)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hse)]
        with u hu hu'
      exact ⟨hu', hu.2⟩
  · -- injectivity
    have key : ∀ s ∈ Ico 0 (e + (b - a)), ∀ u ∈ Ico 0 (e + (b - a)), s < e → e ≤ u →
        γ s ≠ γ u := by
      intro s hs u hu hse heu heq
      rw [hγ1 s hse, hγ2 u heu] at heq
      exact hout (a + (u - e)) ⟨by linarith, by linarith [hu.2]⟩ ⟨s, ⟨hs.1, hse⟩, heq⟩
    intro s hs u hu heq
    rcases lt_or_ge s e with hse | hse <;> rcases lt_or_ge u e with hue | hue
    · rw [hγ1 s hse, hγ1 u hue] at heq
      exact hα.inj ⟨hs.1, hse⟩ ⟨hu.1, hue⟩ heq
    · exact absurd heq (key s hs u hu hse hue)
    · exact absurd heq.symm (key u hu s hs hue hse)
    · rw [hγ2 s hse, hγ2 u hue] at heq
      have := hφ.inj (hIco ⟨by linarith, by linarith [hs.2]⟩)
        (hIco ⟨by linarith, by linarith [hu.2]⟩) heq
      linarith
  · -- openness
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨s, ⟨hsU, hs⟩, rfl⟩
    rcases lt_trichotomy s e with hse | hse | hse
    · refine ⟨α '' ((U ∩ Iio e) ∩ Ico 0 e), ?_, hα.isOpen _ (hU.inter isOpen_Iio),
        ⟨s, ⟨⟨hsU, hse⟩, hs.1, hse⟩, (hγ1 s hse).symm⟩⟩
      rintro _ ⟨u, ⟨⟨huU, hue⟩, hu⟩, rfl⟩
      exact ⟨u, ⟨huU, hu.1, hue.trans hbe⟩, hγ1 u hue⟩
    · subst s
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU e hsU
      set m := min η (min (b - a) e) with hm
      have hm0 : 0 < m := lt_min hη (lt_min (sub_pos.mpr hab) he)
      have hm1 : m ≤ η := min_le_left _ _
      have hm2 : m ≤ b - a := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : m ≤ e := (min_le_right _ _).trans (min_le_right _ _)
      have hUm : ∀ u, e - m < u → u < e + m → u ∈ U := fun u h1 h2 => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      -- a parameter of the chart just before the exit, mapped close to the end of the arc
      have h1 : ∀ᶠ r in 𝓝[<] a, e - m < h r := (tendsto_order.mp hT).1 _ (by linarith)
      obtain ⟨r, hr, hr'⟩ := (h1.and (Ico_mem_nhdsLT hta)).exists
      set δ := min (a - r) m with hδ
      have hδ0 : 0 < δ := lt_min (sub_pos.mpr hr'.2) hm0
      refine ⟨φ '' ((Ioo (a - δ) (a + δ) ∩ Iio b) ∩ J), ?_,
        hφ.isOpen _ (isOpen_Ioo.inter isOpen_Iio),
        ⟨a, ⟨⟨⟨by linarith, by linarith⟩, hab⟩, haJ⟩, by rw [hγ2 e le_rfl, sub_self, add_zero]⟩⟩
      rintro _ ⟨q, ⟨⟨hq, hqb⟩, _⟩, rfl⟩
      have hqt : q ∈ Ico t b :=
        ⟨by linarith [hq.1, min_le_left (a - r) m, hr'.1], hqb⟩
      have hδ1 : δ ≤ a - r := min_le_left _ _
      have hδ2 : δ ≤ m := min_le_right _ _
      rcases lt_or_ge q a with hqa | hqa
      · have hqmem : q ∈ Ico t a := ⟨hqt.1, hqa⟩
        have hrq : r < q := by linarith [hq.1]
        have hlt : h r < h q := hmono hr' hqmem hrq
        have hqe := (hh q hqmem).1
        refine ⟨h q, ⟨hUm _ (hr.trans hlt) (by linarith [hqe.2]), hqe.1, hqe.2.trans hbe⟩, ?_⟩
        rw [hγ1 _ hqe.2, (hh q hqmem).2]
      · have h2 : q < a + m := by linarith [hq.2]
        refine ⟨e + (q - a), ⟨hUm _ (by linarith) (by linarith), by linarith, by linarith⟩, ?_⟩
        rw [hγ2 _ (by linarith), add_sub_cancel_left, add_sub_cancel]
    · refine ⟨φ '' (((fun q => e + (q - a)) ⁻¹' U ∩ Ioo a b) ∩ J), ?_,
        hφ.isOpen _ ((hU.preimage (by fun_prop)).inter isOpen_Ioo),
        ⟨a + (s - e), ⟨⟨?_, by linarith, by linarith [hs.2]⟩,
          hIco ⟨by linarith, by linarith [hs.2]⟩⟩, (hγ2 s hse.le).symm⟩⟩
      · rintro _ ⟨q, ⟨⟨hqU, hq⟩, _⟩, rfl⟩
        refine ⟨e + (q - a), ⟨hqU, by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
        rw [hγ2 _ (by linarith [hq.1]), add_sub_cancel_left, add_sub_cancel]
      · change e + (a + (s - e) - a) ∈ U
        rw [add_sub_cancel_left, add_sub_cancel]
        exact hsU
  · -- image
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      rcases lt_or_ge s e with hse | hse
      · exact Or.inl ⟨s, ⟨hs.1, hse⟩, (hγ1 s hse).symm⟩
      · exact Or.inr ⟨a + (s - e), ⟨by linarith, by linarith [hs.2]⟩, (hγ2 s hse).symm⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨u, ⟨hu.1, hu.2.trans hbe⟩, hγ1 u hu.2⟩
      · refine ⟨e + (q - a), ⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
        rw [hγ2 _ (by linarith [hq.1]), add_sub_cancel_left, add_sub_cancel]
  · rw [hγ1 0 he, h0]

/-- Close a half open arc by a half chart which leaves it on the left. -/
private theorem close [T2Space X] [CompactSpace X] [ConnectedSpace X] {x₀ : X} {φ α : ℝ → X}
    {e t b : ℝ} (he : 0 < e) (hφ : ArcChart (Ico 0 1) φ) (hα : ArcChart (Ico 0 e) α)
    (h0 : α 0 = x₀) (hb : 0 ≤ b) (hbt : b < t) (ht : t < 1)
    (hin : ∀ s ∈ Ioo b 1, φ s ∈ α '' Ico 0 e) (hout : ∀ s ∈ Icc 0 b, φ s ∉ α '' Ico 0 e) :
    FullArc x₀ := by
  -- the reflected chart leaves the arc on the right
  set ψ : ℝ → X := fun s => φ (-s) with hψ
  have hψc : ArcChart (Ioc (-1) 0) ψ := by
    have hmaps : MapsTo (fun s : ℝ => -s) (Ioc (-1) 0) (Ico 0 1) := fun s hs =>
      ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩
    refine ⟨hφ.cont.comp continuous_neg.continuousOn hmaps, fun s hs r hr h => ?_, fun U hU => ?_⟩
    · exact neg_injective (hφ.inj (hmaps hs) (hmaps hr) h)
    · have : ψ '' (U ∩ Ioc (-1) 0) = φ '' ((fun s => -s) ⁻¹' U ∩ Ico 0 1) := by
        apply Subset.antisymm
        · rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
          exact ⟨-s, ⟨by simpa using hs, hmaps hs'⟩, rfl⟩
        · rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
          exact ⟨-s, ⟨hs, by linarith [hs'.2], by linarith [hs'.1]⟩, by simp [hψ]⟩
      rw [this]
      exact hφ.isOpen _ (hU.preimage continuous_neg)
  have hIcc : Icc (-t) (-b) ⊆ Ioc (-1 : ℝ) 0 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨h, hh, hmono, hc, hT⟩ := exit_right hψc hα (neg_lt_neg hbt) hIcc
    (fun s hs => hin (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (by simpa only [hψ, neg_neg] using hout b ⟨hb, le_rfl⟩)
  set γ : ℝ → X := fun s => if s < e then α s else φ (b - (s - e)) with hγ
  have hγ1 : ∀ s < e, γ s = α s := fun s hs => if_pos hs
  have hγ2 : ∀ s, e ≤ s → γ s = φ (b - (s - e)) := fun s hs => if_neg (not_lt.mpr hs)
  have hbJ : b ∈ Ico (0 : ℝ) 1 := ⟨hb, hbt.trans ht⟩
  have hcont : ContinuousOn γ (Icc 0 (e + b)) := by
    intro s hs
    rcases lt_trichotomy s e with hse | hse | hse
    · have h2 : ContinuousWithinAt γ (Ico 0 e) s :=
        (hα.cont s ⟨hs.1, hse⟩).congr (fun u hu => hγ1 u hu.2) (hγ1 s hse)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hse)]
        with u hu hu'
      exact ⟨hu.1, hu'⟩
    · subst s
      rw [ContinuousWithinAt, tendsto_nhds]
      intro V hV hsV
      rw [hγ2 e le_rfl, sub_self, sub_zero] at hsV
      have h2 : ∀ᶠ r in 𝓝[Ico (0 : ℝ) 1] b, φ r ∈ V :=
        (hφ.cont b hbJ).tendsto.eventually (hV.mem_nhds hsV)
      obtain ⟨W, hW, hbW, h3⟩ := mem_nhdsWithin.mp h2
      obtain ⟨η, hη, h4⟩ := Metric.isOpen_iff.mp hW b hbW
      have h5 : ∀ᶠ r in 𝓝[<] (-b), -b - η < r :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
      obtain ⟨r, hr, hr'⟩ := (h5.and (Ico_mem_nhdsLT (neg_lt_neg hbt))).exists
      set δ := min (e - h r) η with hδ
      have hδ0 : 0 < δ := lt_min (sub_pos.mpr (hh r hr').1.2) hη
      have hδ1 : δ ≤ e - h r := min_le_left _ _
      have hδ2 : δ ≤ η := min_le_right _ _
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
        (show e - δ < e by linarith) (show e < e + δ by linarith))] with u hu hu'
      change γ u ∈ V
      rcases lt_or_ge u e with hue | hue
      · rw [hγ1 u hue]
        have hu1 : u ∈ Ico (h (-t)) e :=
          ⟨(hmono.monotoneOn ⟨le_rfl, neg_lt_neg hbt⟩ hr' hr'.1).trans (by linarith [hu'.1]),
            hue⟩
        obtain ⟨q, hq, hqu⟩ := image_of_exit (neg_lt_neg hbt) hc hT hu1
        have hrq : r < q := by
          by_contra hcon
          have := hmono.monotoneOn hq hr' (not_lt.mp hcon)
          linarith [hu'.1]
        rw [← hqu, (hh q hq).2]
        refine h3 ⟨h4 ?_, by linarith [hq.2], by linarith [hq.1]⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hq.2]
      · rw [hγ2 u hue]
        refine h3 ⟨h4 ?_, by linarith [hu.2], by linarith [hu, hbt.trans ht]⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu'.2]
    · have h1 : ContinuousWithinAt (fun u => φ (b - (u - e))) (Ioc e (e + b)) s := by
        refine (hφ.cont _ ⟨by linarith [hs.2], by linarith [hbt.trans ht]⟩).comp
          (f := fun u => b - (u - e)) (by fun_prop)
          (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hbt.trans ht]⟩)
      have h2 : ContinuousWithinAt γ (Ioc e (e + b)) s :=
        h1.congr (fun u hu => hγ2 u hu.1.le) (hγ2 s hse.le)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hse)]
        with u hu hu'
      exact ⟨hu', hu.2⟩
  have hinj : InjOn γ (Icc 0 (e + b)) := by
    have key : ∀ s ∈ Icc 0 (e + b), ∀ u ∈ Icc 0 (e + b), s < e → e ≤ u → γ s ≠ γ u := by
      intro s hs u hu hse heu heq
      rw [hγ1 s hse, hγ2 u heu] at heq
      exact hout (b - (u - e)) ⟨by linarith [hu.2], by linarith⟩ ⟨s, ⟨hs.1, hse⟩, heq⟩
    intro s hs u hu heq
    rcases lt_or_ge s e with hse | hse <;> rcases lt_or_ge u e with hue | hue
    · rw [hγ1 s hse, hγ1 u hue] at heq
      exact hα.inj ⟨hs.1, hse⟩ ⟨hu.1, hue⟩ heq
    · exact absurd heq (key s hs u hu hse hue)
    · exact absurd heq.symm (key u hu s hs hue hse)
    · rw [hγ2 s hse, hγ2 u hue] at heq
      have := hφ.inj ⟨by linarith [hs.2], by linarith [hbt.trans ht]⟩
        ⟨by linarith [hu.2], by linarith [hbt.trans ht]⟩ heq
      linarith
  refine ⟨e + b, γ, by linarith, hcont, hinj, by rw [hγ1 0 he, h0], ?_⟩
  have himg : γ '' Icc 0 (e + b) = α '' Ico 0 e ∪ φ '' Ico 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      rcases lt_or_ge s e with hse | hse
      · exact Or.inl ⟨s, ⟨hs.1, hse⟩, (hγ1 s hse).symm⟩
      · exact Or.inr ⟨b - (s - e), ⟨by linarith [hs.2], by linarith [hbt.trans ht]⟩,
          (hγ2 s hse).symm⟩
    · have hleft : α '' Ico 0 e ⊆ γ '' Icc 0 (e + b) := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, hγ1 u hu.2⟩
      rintro x (hx | ⟨q, hq, rfl⟩)
      · exact hleft hx
      · rcases le_or_gt q b with hqb | hqb
        · refine ⟨e + (b - q), ⟨by linarith, by linarith [hq.1]⟩, ?_⟩
          rw [hγ2 _ (by linarith), add_sub_cancel_left, sub_sub_cancel]
        · exact hleft (hin q ⟨hqb, hq.2⟩)
  have hopen : IsOpen (γ '' Icc 0 (e + b)) := by
    rw [himg]
    have h1 := hα.isOpen univ isOpen_univ
    have h2 := hφ.isOpen univ isOpen_univ
    rw [univ_inter] at h1 h2
    exact h1.union h2
  exact IsClopen.eq_univ ⟨(isCompact_Icc.image_of_continuousOn hcont).isClosed, hopen⟩
    ⟨γ 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩

/-- A half open arc is not all of a compact space. -/
private theorem image_ne_univ [CompactSpace X] {α : ℝ → X} {e : ℝ} (he : 0 < e)
    (hα : ArcChart (Ico 0 e) α) : α '' Ico 0 e ≠ univ := by
  intro h
  have hr : ∀ n : ℕ, e - e / (n + 2) ∈ Ico 0 e := fun n => by
    have h1 : (0 : ℝ) < n + 2 := by positivity
    have h2 : e / (n + 2) ≤ e := div_le_self he.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    exact ⟨sub_nonneg.mpr h2, sub_lt_self _ (div_pos he h1)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => α '' (Iio (e - e / (n + 2)) ∩ Ico 0 e))
    (fun n => hα.isOpen _ isOpen_Iio) (fun x _ => by
      rw [← h] at *
      have hx : x ∈ α '' Ico 0 e := by assumption
      obtain ⟨s, hs, rfl⟩ := hx
      have h1 : 0 < e - s := sub_pos.mpr hs.2
      obtain ⟨n, hn⟩ := exists_nat_gt (e / (e - s))
      refine mem_iUnion.mpr ⟨n, s, ⟨?_, hs⟩, rfl⟩
      have h2 : e / (n + 2) < e - s := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ h1] at hn
        nlinarith
      change s < e - e / (n + 2)
      linarith)
  set N := t.sup id with hN
  have h1 : α (e - e / (N + 2)) ∈ (univ : Set X) := mem_univ _
  obtain ⟨n, hn, s, ⟨hs, hs'⟩, heq⟩ := mem_iUnion₂.mp (ht h1)
  have h2 : s = e - e / (N + 2) := hα.inj hs' (hr N) heq
  have h3 : (n : ℝ) ≤ N := by exact_mod_cast Finset.le_sup (f := id) hn
  have h4 : e / ((N : ℝ) + 2) ≤ e / (n + 2) :=
    div_le_div_of_nonneg_left he.le (by positivity) (by linarith)
  change s < e - e / (n + 2) at hs
  linarith

/-- Absorb one more chart into a half open arc, or close the arc. -/
private theorem absorb [T2Space X] [CompactSpace X] [ConnectedSpace X] {x₀ : X} {J : Set ℝ}
    {φ α : ℝ → X} {e : ℝ} (hJ : ArcDomain J) (hφ : ArcChart J φ) (he : 0 < e)
    (hα : ArcChart (Ico 0 e) α) (h0 : α 0 = x₀) (hmeet : (φ '' J ∩ α '' Ico 0 e).Nonempty)
    (hout : ¬ φ '' J ⊆ α '' Ico 0 e) :
    FullArc x₀ ∨ ∃ A', HalfArc x₀ A' ∧ α '' Ico 0 e ∪ φ '' J ⊆ A' := by
  set A := α '' Ico 0 e with hA
  have hAo : IsOpen A := by
    have := hα.isOpen univ isOpen_univ
    rwa [univ_inter] at this
  obtain ⟨_, ⟨t, htJ, rfl⟩, htA⟩ := hmeet
  obtain ⟨t₁, ht1J, ht1A⟩ : ∃ s ∈ J, φ s ∉ A := by
    obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := not_subset.mp hout
    exact ⟨s, hs, h⟩
  have hoc := ordConnected_domain hJ
  -- first exits on both sides
  have hright : ∀ s ∈ J, φ s ∈ A → ∀ u ∈ J, φ u ∉ A → s < u →
      ∃ a ∈ J, s < a ∧ a ≤ u ∧ φ a ∉ A ∧ ∀ r ∈ Ico s a, φ r ∈ A := by
    intro s hs hsA u hu huA hsu
    have hsub : Icc s u ⊆ J := hoc.out hs hu
    set E := Icc s u ∩ φ ⁻¹' Aᶜ with hE
    have hEc : IsClosed E :=
      (hφ.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hAo.isClosed_compl
    have hEne : E.Nonempty := ⟨u, ⟨hsu.le, le_rfl⟩, huA⟩
    have hEb : BddBelow E := ⟨s, fun r hr => hr.1.1⟩
    have haE := hEc.csInf_mem hEne hEb
    refine ⟨sInf E, hsub haE.1, lt_of_le_of_ne haE.1.1 (fun h => haE.2 (h ▸ hsA)), haE.1.2,
      haE.2, fun r hr => ?_⟩
    by_contra hcon
    exact hr.2.not_ge (csInf_le hEb ⟨⟨hr.1, hr.2.le.trans haE.1.2⟩, hcon⟩)
  have hleft : ∀ s ∈ J, φ s ∈ A → ∀ u ∈ J, φ u ∉ A → u < s →
      ∃ b ∈ J, b < s ∧ u ≤ b ∧ φ b ∉ A ∧ ∀ r ∈ Ioc b s, φ r ∈ A := by
    intro s hs hsA u hu huA hus
    have hsub : Icc u s ⊆ J := hoc.out hu hs
    set E := Icc u s ∩ φ ⁻¹' Aᶜ with hE
    have hEc : IsClosed E :=
      (hφ.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hAo.isClosed_compl
    have hEne : E.Nonempty := ⟨u, ⟨le_rfl, hus.le⟩, huA⟩
    have hEb : BddAbove E := ⟨s, fun r hr => hr.1.2⟩
    have haE := hEc.csSup_mem hEne hEb
    refine ⟨sSup E, hsub haE.1, lt_of_le_of_ne haE.1.2 (fun h => haE.2 (h ▸ hsA)), haE.1.1,
      haE.2, fun r hr => ?_⟩
    by_contra hcon
    exact hr.1.not_ge (le_csSup hEb ⟨⟨haE.1.1.trans hr.1.le, hr.2⟩, hcon⟩)
  -- the values next to an exit fill the end of the arc
  have htailR : ∀ s a, s < a → Icc s a ⊆ J → (∀ r ∈ Ico s a, φ r ∈ A) → φ a ∉ A →
      ∃ l < e, ∀ u ∈ Ioo l e, ∃ r ∈ Ico s a, α u = φ r := by
    intro s a hsa hsub hin hex
    obtain ⟨h, hh, -, hc, hT⟩ := exit_right hφ hα hsa hsub hin hex
    refine ⟨h s, (hh s ⟨le_rfl, hsa⟩).1.2, fun u hu => ?_⟩
    obtain ⟨r, hr, hru⟩ := image_of_exit hsa hc hT ⟨hu.1.le, hu.2⟩
    exact ⟨r, hr, by rw [← hru, (hh r hr).2]⟩
  have htailL : ∀ b s, b < s → Icc b s ⊆ J → (∀ r ∈ Ioc b s, φ r ∈ A) → φ b ∉ A →
      ∃ l < e, ∀ u ∈ Ioo l e, ∃ r ∈ Ioc b s, α u = φ r := by
    intro b s hbs hsub hin hex
    have hmaps : MapsTo (fun r : ℝ => -r) ((fun r => -r) ⁻¹' J) J := fun r hr => hr
    have hψ : ArcChart ((fun r => -r) ⁻¹' J) (fun r => φ (-r)) := by
      refine ⟨hφ.cont.comp continuous_neg.continuousOn hmaps, fun x hx y hy h => ?_,
        fun U hU => ?_⟩
      · exact neg_injective (hφ.inj hx hy h)
      · have : (fun r => φ (-r)) '' (U ∩ (fun r => -r) ⁻¹' J) =
            φ '' ((fun r => -r) ⁻¹' U ∩ J) := by
          apply Subset.antisymm
          · rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
            exact ⟨-r, ⟨by simpa using hr, hr'⟩, rfl⟩
          · rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
            exact ⟨-r, ⟨hr, by simpa using hr'⟩, by simp⟩
        rw [this]
        exact hφ.isOpen _ (hU.preimage continuous_neg)
    obtain ⟨h, hh, -, hc, hT⟩ := exit_right hψ hα (neg_lt_neg hbs)
      (fun r hr => hsub ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (fun r hr => hin (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (by simpa only [neg_neg] using hex)
    refine ⟨h (-s), (hh (-s) ⟨le_rfl, neg_lt_neg hbs⟩).1.2, fun u hu => ?_⟩
    obtain ⟨r, hr, hru⟩ := image_of_exit (neg_lt_neg hbs) hc hT ⟨hu.1.le, hu.2⟩
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by rw [← hru, (hh r hr).2]⟩
  -- disjoint exit intervals are impossible
  have hdisj : ∀ b s s' a, b < s → s < s' → s' < a → Icc b s ⊆ J → Icc s' a ⊆ J →
      (∀ r ∈ Ioc b s, φ r ∈ A) → φ b ∉ A → (∀ r ∈ Ico s' a, φ r ∈ A) → φ a ∉ A → False := by
    intro b s s' a hbs hss hsa h1 h2 h3 h4 h5 h6
    obtain ⟨l, hl, hL⟩ := htailL b s hbs h1 h3 h4
    obtain ⟨l', hl', hR⟩ := htailR s' a hsa h2 h5 h6
    have hm : max l l' < e := max_lt hl hl'
    have hu1 : (max l l' + e) / 2 ∈ Ioo l e :=
      ⟨by linarith [le_max_left l l'], by linarith⟩
    have hu2 : (max l l' + e) / 2 ∈ Ioo l' e :=
      ⟨by linarith [le_max_right l l'], by linarith⟩
    obtain ⟨r, hr, e1⟩ := hL _ hu1
    obtain ⟨r', hr', e2⟩ := hR _ hu2
    have := hφ.inj (h1 (Ioc_subset_Icc_self hr)) (h2 (Ico_subset_Icc_self hr'))
      (e1.symm.trans e2)
    linarith [hr.2, hr'.1]
  have hboth : ∀ s ∈ J, φ s ∈ A → ∀ u ∈ J, φ u ∉ A → s < u →
      ∀ s' ∈ J, φ s' ∈ A → ∀ u' ∈ J, φ u' ∉ A → u' < s' → False := by
    intro s hs hsA u hu huA hsu s' hs' hs'A u' hu' hu'A hus
    obtain ⟨a, haJ, hsa, -, haA, hin⟩ := hright s hs hsA u hu huA hsu
    obtain ⟨b, hbJ, hbs, -, hbA, hin'⟩ := hleft s' hs' hs'A u' hu' hu'A hus
    have hR : Icc s a ⊆ J := hoc.out hs haJ
    have hL : Icc b s' ⊆ J := hoc.out hbJ hs'
    rcases lt_or_ge b a with hba | hba
    swap
    · -- the two intervals lie on opposite sides
      have h1 : s < b := hsa.trans_le hba
      obtain ⟨l, hl, hT1⟩ := htailR s a hsa hR hin haA
      obtain ⟨l', hl', hT2⟩ := htailL b s' hbs hL hin' hbA
      have hm : max l l' < e := max_lt hl hl'
      obtain ⟨r, hr, e1⟩ := hT1 ((max l l' + e) / 2)
        ⟨by linarith [le_max_left l l'], by linarith⟩
      obtain ⟨r', hr', e2⟩ := hT2 ((max l l' + e) / 2)
        ⟨by linarith [le_max_right l l'], by linarith⟩
      have := hφ.inj (hR (Ico_subset_Icc_self hr)) (hL (Ioc_subset_Icc_self hr'))
        (e1.symm.trans e2)
      linarith [hr.2, hr'.1]
    rcases lt_or_ge s s' with hss | hss
    · -- the intervals overlap or are separated to the right
      have hm : max b s < min a s' := max_lt (lt_min hba hbs) (lt_min hsa hss)
      set p := max b s with hp
      set q := min a s' with hq
      have hbp : b ≤ p := le_max_left _ _
      have hsp : s ≤ p := le_max_right _ _
      have hqa : q ≤ a := min_le_left _ _
      have hqs : q ≤ s' := min_le_right _ _
      set c := (p + q) / 2 with hc
      set d := (c + q) / 2 with hd
      have hpc : p < c := by linarith
      have hcd : c < d := by linarith
      have hdq : d < q := by linarith
      exact hdisj b c d a (by linarith) hcd (by linarith)
        ((Icc_subset_Icc_right (by linarith)).trans hL)
        ((Icc_subset_Icc_left (by linarith)).trans hR)
        (fun r hr => hin' r ⟨hr.1, by linarith [hr.2]⟩) hbA
        (fun r hr => hin r ⟨by linarith [hr.1], hr.2⟩) haA
    · -- then `s'` is left of `s`
      have h1 : b < s := hbs.trans_le hss
      have hbw : b < (b + s') / 2 := by linarith
      exact hdisj b ((b + s') / 2) s a hbw (by linarith) hsa
        ((Icc_subset_Icc_right (by linarith)).trans hL)
        ((Icc_subset_Icc_left le_rfl).trans hR)
        (fun r hr => hin' r ⟨hr.1, by linarith [hr.2]⟩) hbA hin haA
  have hne : t ≠ t₁ := fun h => ht1A (h ▸ htA)
  have hin_or : ∀ r, φ r ∈ A ∨ φ r ∉ A := fun r => em _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- every point of the arc precedes every other point of the chart
    have hsep : ∀ s ∈ J, φ s ∈ A → ∀ u ∈ J, φ u ∉ A → s < u := by
      intro s hs hsA u hu huA
      rcases lt_trichotomy s u with h | h | h
      · exact h
      · exact absurd (h ▸ hsA) huA
      · exact (hboth t htJ htA t₁ ht1J ht1A hlt s hs hsA u hu huA h).elim
    obtain ⟨a, haJ, hta, -, haA, hin⟩ := hright t htJ htA t₁ ht1J ht1A hlt
    have hbelow : ∀ r ∈ J, r < a → φ r ∈ A := by
      intro r hr hra
      by_contra hcon
      have h1 := hsep t htJ htA r hr hcon
      exact hcon (hin r ⟨h1.le, hra⟩)
    have habove : ∀ r ∈ J, a ≤ r → φ r ∉ A := by
      intro r hr har h
      exact (hsep r hr h a haJ haA).not_ge har
    have h1J : ∀ r ∈ Ico t 1, r ∈ J := by
      intro r hr
      rcases hJ with rfl | rfl
      · exact ⟨htJ.1.trans_le hr.1, hr.2⟩
      · exact ⟨htJ.1.trans hr.1, hr.2⟩
    have ha1 : a < 1 := by
      rcases hJ with rfl | rfl
      exacts [haJ.2, haJ.2]
    have hex := extend (x₀ := x₀) he hφ hα h0 hta ha1 h1J hin
      (fun r hr => habove r (h1J r ⟨hta.le.trans hr.1, hr.2⟩) hr.1)
    refine Or.inr ⟨_, hex, union_subset subset_union_left ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases lt_or_ge r a with h | h
    · exact Or.inl (hbelow r hr h)
    · refine Or.inr ⟨r, ⟨h, ?_⟩, rfl⟩
      rcases hJ with rfl | rfl
      exacts [hr.2, hr.2]
  · have hsep : ∀ s ∈ J, φ s ∈ A → ∀ u ∈ J, φ u ∉ A → u < s := by
      intro s hs hsA u hu huA
      rcases lt_trichotomy u s with h | h | h
      · exact h
      · exact absurd (h ▸ hsA) huA
      · exact (hboth s hs hsA u hu huA h t htJ htA t₁ ht1J ht1A hlt).elim
    obtain ⟨b, hbJ, hbt, -, hbA, hin⟩ := hleft t htJ htA t₁ ht1J ht1A hlt
    have habove : ∀ r ∈ J, b < r → φ r ∈ A := by
      intro r hr hbr
      by_contra hcon
      have h1 := hsep t htJ htA r hr hcon
      exact hcon (hin r ⟨hbr, h1.le⟩)
    have hbelow : ∀ r ∈ J, r ≤ b → φ r ∉ A := by
      intro r hr hrb h
      exact (hsep r hr h b hbJ hbA).not_ge hrb
    rcases hJ with rfl | rfl
    · -- reflect the two sided chart
      have hψ : ArcChart (Ioo (-1) 1) (fun r => φ (-r)) := by
        have hmaps : MapsTo (fun r : ℝ => -r) (Ioo (-1) 1) (Ioo (-1) 1) := fun r hr =>
          ⟨neg_lt_neg hr.2, neg_lt.mp hr.1⟩
        refine ⟨hφ.cont.comp continuous_neg.continuousOn hmaps, fun x hx y hy h => ?_,
          fun U hU => ?_⟩
        · exact neg_injective (hφ.inj (hmaps hx) (hmaps hy) h)
        · have : (fun r => φ (-r)) '' (U ∩ Ioo (-1) 1) =
              φ '' ((fun r => -r) ⁻¹' U ∩ Ioo (-1) 1) := by
            apply Subset.antisymm
            · rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
              exact ⟨-r, ⟨by simpa using hr, hmaps hr'⟩, rfl⟩
            · rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
              exact ⟨-r, ⟨hr, hmaps hr'⟩, by simp⟩
          rw [this]
          exact hφ.isOpen _ (hU.preimage continuous_neg)
      have h1J : ∀ r ∈ Ico (-t) 1, r ∈ Ioo (-1 : ℝ) 1 := fun r hr =>
        ⟨(neg_lt_neg htJ.2).trans_le hr.1, hr.2⟩
      have hex := extend (x₀ := x₀) he hψ hα h0 (neg_lt_neg hbt) (neg_lt.mp hbJ.1) h1J
        (fun r hr => habove (-r) ⟨by linarith [hr.2, hbJ.1], by linarith [hr.1, htJ.2]⟩
          (by linarith [hr.2]))
        (fun r hr => hbelow (-r) ⟨by linarith [hr.2], by linarith [hr.1, hbJ.2]⟩
          (by linarith [hr.1]))
      refine Or.inr ⟨_, hex, union_subset subset_union_left ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      rcases lt_or_ge b r with h | h
      · exact Or.inl (habove r hr h)
      · exact Or.inr ⟨-r, ⟨neg_le_neg h, by linarith [hr.1]⟩, by simp⟩
    · refine Or.inl (close he hφ hα h0 hbJ.1 hbt htJ.2
        (fun r hr => habove r ⟨hbJ.1.trans hr.1.le, hr.2⟩ hr.1)
        (fun r hr => hbelow r ⟨hr.1, hr.2.trans_lt hbJ.2⟩ hr.2))

/-- **A compact connected curve with a boundary point is a closed arc from that point.** -/
theorem exists_arc [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hcharts : ∀ p : X, ∃ J φ, ArcDomain J ∧ ArcChart J φ ∧ p ∈ φ '' J) {x₀ : X}
    (hx₀ : ∃ φ, ArcChart (Ico 0 1) φ ∧ φ 0 = x₀) :
    ∃ (w : ℝ) (g : ℝ → X), 0 < w ∧ ContinuousOn g (Icc 0 w) ∧ InjOn g (Icc 0 w) ∧
      g 0 = x₀ ∧ g '' Icc 0 w = univ := by
  classical
  choose J φ hJ hφ hp using hcharts
  set V : X → Set X := fun p => φ p '' J p with hV
  have hVo : ∀ p, IsOpen (V p) := fun p => by
    have := (hφ p).isOpen univ isOpen_univ
    rwa [univ_inter] at this
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => mem_iUnion.mpr ⟨p, hp p⟩)
  have key : ∀ n : ℕ, ∀ A, HalfArc x₀ A → (F.filter fun p => ¬ V p ⊆ A).card = n →
      FullArc x₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro A ⟨e, α, he, hα, rfl, h0⟩ hn
      set A := α '' Ico 0 e with hA
      have hAo : IsOpen A := by
        have := hα.isOpen univ isOpen_univ
        rwa [univ_inter] at this
      have hAne : A.Nonempty := ⟨α 0, 0, ⟨le_rfl, he⟩, rfl⟩
      obtain ⟨p, hpF, hmeet, hout⟩ : ∃ p ∈ F, (V p ∩ A).Nonempty ∧ ¬ V p ⊆ A := by
        by_contra hcon
        push Not at hcon
        have hc : IsOpen Aᶜ := by
          rw [isOpen_iff_forall_mem_open]
          intro x hx
          obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp (hF (mem_univ x))
          refine ⟨V p, fun y hy hyA => hx ?_, hVo p, hxp⟩
          exact hcon p hpF ⟨y, hy, hyA⟩ hxp
        exact image_ne_univ he hα (IsClopen.eq_univ ⟨⟨hc⟩, hAo⟩ hAne)
      rcases absorb (x₀ := x₀) (hJ p) (hφ p) he hα h0 hmeet hout with h | ⟨A', hA', hsub⟩
      · exact h
      refine ih _ ?_ A' hA' rfl
      rw [← hn]
      refine Finset.card_lt_card ⟨fun q hq => ?_, fun h => ?_⟩
      · rw [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, fun h => hq.2 (h.trans (subset_union_left.trans hsub))⟩
      · have h1 := h (Finset.mem_filter.mpr ⟨hpF, hout⟩)
        exact (Finset.mem_filter.mp h1).2 (subset_union_right.trans hsub)
  obtain ⟨α, hα, h0⟩ := hx₀
  exact key _ _ ⟨1, α, one_pos, hα, rfl, h0⟩ rfl

end HearingTetrahedra.Wave.OrbitCover
