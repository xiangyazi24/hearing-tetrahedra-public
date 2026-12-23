import HearingTetrahedra.Wave.RowEvaluation.PoleCut
import HearingTetrahedra.Wave.RowEvaluation.PoleTransport
import HearingTetrahedra.Wave.RowEvaluation.SectionLinkChain
import HearingTetrahedra.Wave.RowEvaluation.TraceValue

/-!
# The trace of a chain whose first front has a pole

The apertures of the marks between are chosen from the last mark backwards, uniformly in the
distance from the pole. The two marks at the base point carry arbitrary smooth functions with
small support. If these marks read a value from the front that has passed the later gaps, then
the trace of the chain is the value that the law of the total delay reads, up to rapid decay.
-/

noncomputable section

open Filter MeasureTheory Set Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.RowEvaluation

namespace EndLink

variable {r : ℕ} {D : EndLink r} {L : ℝ}

/-- The gaps, the marks and the frame of the chain, without a density. -/
def skeleton (D : EndLink r) : SectionLink r where
  first := D.first
  firstDelay := D.firstDelay
  model := D.model
  place := D.place
  image := D.image
  delay := D.delay
  center := D.center
  base := D.base
  frame := D.frame
  dir := D.dir
  shift := D.shift
  density := 0
  turn := D.turn
  chart := 0
  jacobian := 0
  length := 0
  slope := 0
  radius := 0

/-- The later gaps are treated by images. -/
theorem Fits.byImages (h : D.Fits L) : ∀ j, (D.model j).ByImages := by
  obtain ⟨a, ρ, R, hρ, _, _, _, _, _, h1⟩ := h.clear
  exact (h1 0 ⟨le_rfl, hρ.le⟩).byImages

/-- The modes of all gaps are regular. -/
theorem Fits.modes_regular (h : D.Fits L) (regular : ModelsRegular) (j : Fin (r + 3)) :
    (D.modes j).Regular := by
  refine Fin.cases h.regular (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
  · simp only [modes, Fin.cons_succ, Fin.snoc_last]
    exact regular .free trivial _
  · simp only [modes, Fin.cons_succ, Fin.snoc_castSucc]
    refine regular _ ?_ _
    have h1 := h.byImages j
    cases hj : D.model j with
    | free => trivial
    | image n => trivial
    | wedge β => rw [hj] at h1; exact h1.elim
    | edgeProduct β => rw [hj] at h1; exact h1.elim

/-- The gaps between send the front to the arrived front, on a large ball of positions. -/
private theorem sends_pole {E : LinkData r} {A : ℝ} {δ : ℝ}
    (h1 : ∀ y, E.aperture (0 : Fin (r + 2)).succ y ≠ 0 → ‖y‖ ≤ A)
    (h0 : ∀ y, E.aperture 0 y ≠ 0 → ‖y‖ ≤ A ∧ ‖y - D.base‖ ≤ δ)
    (h2 : ∀ y, E.aperture (Fin.last (r + 2)) y ≠ 0 → ‖y‖ ≤ A ∧ ‖y - D.base‖ ≤ δ)
    (hpath : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : Point, ‖y - D.base‖ ≤ δ → ‖z - D.base‖ ≤ δ →
      ∀ k : ℝ, 1 ≤ k → ‖pathOp (r + 1) (fun j => (E.model j).modes (E.place j))
        (fun j => timeTest (E.lw j.castSucc.succ) k)
          (fun j y => (E.aperture j.castSucc.succ y : ℂ))
            (poleWave D.sign D.dir D.shift D.numer D.plane k z) y - pathSign D.model D.image *
              poleWave D.sign (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) D.numer
                D.plane k z y‖ ≤ C / k ^ N) :
    E.Sends (cutKernel D.front A) (cutKernel D.arrived A) := by
  intro N
  obtain ⟨C, hC, hp⟩ := hpath (N + 2)
  refine ⟨C, 1, hC, fun τ l hl z y hz hy => ?_⟩
  have hl0 : 0 < l := one_pos.trans_le hl
  have e1 : (fun j : Fin (r + 1) => E.modes j.castSucc.succ) =
      fun j => (E.model j).modes (E.place j) := funext E.modes_mid
  have e2 : (fun j : Fin (r + 1) => E.test τ l j.castSucc.succ) =
      fun j => timeTest (E.lw j.castSucc.succ) l := by
    funext j
    refine E.test_of_ne ?_ τ l
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp h)
  have e3 : sentWave E.modes (E.test τ l) E.ap (cutKernel D.front A l) z y =
      pathOp (r + 1) (fun j => (E.model j).modes (E.place j))
        (fun j => timeTest (E.lw j.castSucc.succ) l)
          (fun j y => (E.aperture j.castSucc.succ y : ℂ))
            (poleWave D.sign D.dir D.shift D.numer D.plane l z) y * frontConst l := by
    rw [sentWave, e1, e2, ← pathOp_mul_const]
    simp only [pathOp]
    congr 2
    funext x
    by_cases hx : E.aperture (0 : Fin (r + 2)).succ x = 0
    · have hx' : E.aperture (0 : Fin (r + 1)).castSucc.succ x = 0 := hx
      simp only [LinkData.ap, hx', Complex.ofReal_zero, zero_mul]
    · rw [cutKernel_eq (x := (x, z)) hl (h1 x hx) (h0 z hz).1, front, poleKernel,
        mul_comm (frontConst l)]
      rfl
  have e4 : cutKernel D.arrived A l (z, y) = pathSign D.model D.image *
      poleWave D.sign (pullDir D.turn D.dir) (pullShift D.turn D.dir D.shift) D.numer D.plane l
        z y * frontConst l := by
    rw [cutKernel_eq (x := (z, y)) hl (h0 z hz).1 (h2 y hy).1, arrived]
    ring
  rw [e3, e4, ← sub_mul, norm_mul, mul_comm]
  refine (mul_le_mul (norm_frontConst_le l) (hp y z (h2 y hy).2 (h0 z hz).2 l hl) (norm_nonneg _)
    (sq_nonneg l)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- The trace of the chain with fixed apertures and a fixed step function. -/
private theorem Fits.rapidDecay_chain (h : D.Fits L) (regular : ModelsRegular) {ρ₁ : ℝ → ℝ}
    (hρ₁ : ContDiff ℝ ∞ ρ₁ ∧ HasCompactSupport ρ₁) {δ₁ δ₂ : ℝ}
    (hfront : HasFront D.first (fun t => (ρ₁ t : ℂ)) D.front (D.center 0) D.base δ₁)
    {c : Fin (r + 3) → Point → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j))
    (hs₁ : tsupport (c (0 : Fin (r + 2)).succ) ⊆ Metric.ball (D.center 0) δ₁)
    (hs₀ : tsupport (c 0) ⊆ Metric.ball D.base δ₁)
    {a : Dir} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (ha : poleCoord D.sign a = 0)
    (hn : tsupport D.numer ⊆ Metric.closedBall a ρ₀)
    (hq : tsupport D.plane ⊆ Metric.closedBall (a 0, a 1) ρ₀)
    (hpath : LayerPath D.model D.place D.image D.delay D.base D.dir (layerPhase D.sign D.shift)
      ({D.base} ×ˢ Icc 0 ρ₀) (poleBox a ρ₀) (fun j => c j.castSucc.succ) δ₂)
    (hs₀' : ∀ y, c 0 y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hs₂ : ∀ y, c (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ₂)
    (hchamber : ∀ y, c (0 : Fin (r + 2)).succ y ≠ 0 → D.place 0 y ∈ (D.model 0).images.chamber)
    {f : ℝ → ℝ} {r₁ : ℝ} (hf : StepFunction r₁ f) {κ₁ : ℝ → ℝ}
    (hκ₁ : ContDiff ℝ ∞ κ₁ ∧ HasCompactSupport κ₁) {η₁ : ℝ} (hη₁ : tsupport κ₁ ⊆ Icc (-η₁) η₁)
    {Φ : ℝ → ℂ} (hΦ : Measurable Φ) (hΦb : ∃ (B : ℝ) (m : ℕ), ∀ l, ‖Φ l‖ ≤ B * (1 + l ^ 2) ^ m)
    (hbase : D.BaseValue (c 0) (c (Fin.last (r + 2))) f η₁ Φ)
    {t₁ t₂ : ℝ} (h1 : ∀ s, |s - D.firstDelay| ≤ t₁ → ρ₁ s = 1)
    (h2 : ∀ s, |s - 0| ≤ t₂ → κ₁ s = 1) {δ ε η : ℝ} (hδ : (r + 1) * δ ≤ t₁ / 3)
    (hδ' : δ ≤ δ₂) (hε : ε ≤ t₁ / 3) (hη : η ≤ t₁ / 3) (hη' : η ≤ t₂)
    {κ : Fin (r + 1) → ℝ → ℝ} {ρ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hlaws : DelayLaws D.delay L δ ε η κ ρ g) :
    RapidDecay fun k => chainTrace D.modes
      (fun z => ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ)) k -
        delayReading (fun T => ((T * ρ T : ℝ) : ℂ)) Φ k := by
  let E := D.skeleton.chain c ρ₁ κ₁ κ g f
  obtain ⟨_, l1, l2⟩ := SectionLink.chain_law (D := D.skeleton) c ρ₁ κ₁ κ g f
  have hE : E.Admissible := SectionLink.admissible_chain (D := D.skeleton) h.byImages hc hρ₁ hκ₁
    (fun j => ⟨hlaws.smooth j, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hlaws.support j)⟩) hlaws.joint_smooth hlaws.joint_compact hf hchamber
  have hmodes : E.modes = D.modes := SectionLink.chain_modes (D := D.skeleton) c ρ₁ κ₁ κ g f
  have hreg (j) : (E.modes j).Regular := by
    rw [hmodes]
    exact h.modes_regular regular j
  have hlw (j : Fin (r + 1)) : E.lw j.castSucc.succ = fun s => (κ j s : ℂ) := by
    funext s
    rw [LinkData.lw, l1]
  choose A₀ hA₀ using fun j => (hc j).2.isCompact.isBounded.exists_norm_le
  let A := ∑ j, |A₀ j| + (‖D.center 0‖ + ‖D.base‖ + |δ₁|)
  have hsum : 0 ≤ ∑ j, |A₀ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA (j) (y) (hy : c j y ≠ 0) : ‖y‖ ≤ A := by
    refine (hA₀ j y (subset_tsupport _ hy)).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j => |A₀ j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_right (by positivity))))
  have hcenter : ‖D.center 0‖ + δ₁ ≤ A := by
    linarith [le_abs_self δ₁, norm_nonneg D.base]
  have hbaseA : ‖D.base‖ + δ₁ ≤ A := by
    linarith [le_abs_self δ₁, norm_nonneg (D.center 0)]
  have hν' := contDiff_pullDir D.turn h.dir_smooth
  have hM' := contDiff_pullShift D.turn h.dir_smooth h.shift_smooth
  have hKm (l : ℝ) : Measurable (D.front l) :=
    ((measurable_poleWave h.dir_smooth h.shift_smooth h.numer_smooth h.plane_smooth l).comp
      measurable_swap).const_mul _
  have hVm (l : ℝ) : Measurable (D.arrived l) :=
    (measurable_poleWave hν' hM' h.numer_smooth h.plane_smooth l).mul_const _
  have hKb (l : ℝ) (hl : 1 ≤ l) : ∃ C : ℝ, ∀ x : Point × Point, ‖x.1‖ ≤ A → ‖x.2‖ ≤ A →
      ‖D.front l x‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_poleWave_bound h.sign_eq h.dir_smooth h.shift_smooth h.numer_smooth ha
      hn D.plane A hl
    refine ⟨‖frontConst l‖ * C, fun x hx hx' => ?_⟩
    rw [EndLink.front, poleKernel, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _ hx' hx) (norm_nonneg _)
  have hVb (l : ℝ) (hl : 1 ≤ l) : ∃ C : ℝ, ∀ x : Point × Point, ‖x.1‖ ≤ A → ‖x.2‖ ≤ A →
      ‖D.arrived l x‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_poleWave_bound h.sign_eq hν' hM' h.numer_smooth ha hn D.plane A hl
    refine ⟨C * ‖pathSign D.model D.image * frontConst l‖, fun x hx hx' => ?_⟩
    rw [arrived, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _ hx hx') (norm_nonneg _)
  have hsend : E.Sends (cutKernel D.front A) (cutKernel D.arrived A) :=
    sends_pole (E := E) (δ := δ₂) (hA _) (fun y hy => ⟨hA _ y hy, hs₀' y hy⟩)
      (fun y hy => ⟨hA _ y hy, hs₂ y hy⟩) fun N =>
        exists_pole_transport h.byImages h.sign_eq h.dir_smooth h.shift_smooth h.dir_two
          h.numer_smooth h.plane_smooth ha hn hq hρ₀ (fun j => (hc _).1) (fun j => (hc _).2) hpath
          h.turn_eq (κ := fun j => E.lw j.castSucc.succ)
          (fun j => by
            rw [hlw]
            exact Complex.ofRealCLM.contDiff.comp (hlaws.smooth j))
          (fun j => by
            rw [hlw]
            exact (hlaws.complex j).1.trans (Metric.closedBall_subset_closedBall hδ'))
          (fun j => by
            rw [hlw]
            exact (hlaws.complex j).2) N
  have hfront' : HasFront E.first (E.lw 0) (cutKernel D.front A) (D.center 0) E.base δ₁ :=
    hfront.cut hcenter hbaseA
  have hmain := hE.exists_main hreg (measurable_cutKernel hKm A) (bounded_cutKernel hKb)
    (measurable_cutKernel hVm A) (bounded_cutKernel hVb) hfront' hs₁ hs₀ hsend
    (fun s S hg => by
      rw [l2]
      have h3 := (hlaws.joint_support (subset_tsupport g hg)).1
      refine h2 s ?_
      rw [sub_zero, abs_of_pos h3.1]
      exact h3.2.le.trans hη')
    (η := η₁) (by rwa [l2]) (Φ := Φ) (fun N => by
      obtain ⟨C, hC, h3⟩ := hbase N
      refine ⟨C, hC, fun κ' q1 q2 q3 k hk => ?_⟩
      rw [baseIntegral_cut (c₀ := E.aperture 0) (c := E.ap (Fin.last (r + 2))) _ _ _ _ _ hk
        (hA 0) fun y hy => hA (Fin.last (r + 2)) y fun h' => hy (by
          rw [LinkData.ap]
          exact (congrArg Complex.ofReal h').trans Complex.ofReal_zero)]
      exact h3 κ' q1 q2 q3 k hk)
  have hjt : lawMoment E.jt = fun T => ((T * ρ T : ℝ) : ℂ) := hlaws.moment
  have hγ : ContDiff ℝ ∞ (lawMoment E.jt) := by
    rw [hjt]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_id.mul (contDiff_infty.mpr hlaws.window.smooth))
  have hγc : HasCompactSupport (lawMoment E.jt) := by
    rw [hjt]
    exact (hlaws.window.compact.mul_left (f := fun T => T)).comp_left (g := Complex.ofReal) rfl
  obtain ⟨ha', hl', hg', hgc', hh⟩ := hE.complex
  obtain ⟨H, hH0, hH⟩ := hE.height_bounded
  obtain ⟨hm, R, C, hC, b1, b2⟩ := ChainData.product_facts fun j =>
    ⟨(ha' j).1.continuous, (ha' j).2⟩
  have hd (j : Fin (r + 3)) : Measurable fun x : Fin (r + 3) → Point => E.height (x j) :=
    hh.continuous.measurable.comp (measurable_pi_apply j)
  obtain ⟨B, m, hB⟩ := hΦb
  have h3 := rapidDecay_chainTrace_value hreg hg' hgc' (fun j => (hl' j).1) (fun j => (hl' j).2)
    (Fin.last (r + 2)) (Y := E.weight) (R := R) (D := (H + H) * C)
    (((hd 0).sub (hd (Fin.last (r + 2)))).mul hm) (by positivity)
    (fun x => by
      rw [LinkData.weight, norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hH _) (hH _))) (b1 x) (norm_nonneg _)
        (by positivity))
    (fun x hx => by rw [LinkData.weight, b2 x hx, mul_zero]) hγ hγc hΦ hB hmain
  have h5 : (fun z : MarkedPoint (r + 2) => ((linkWeight D.base (D.frame 0) c κ g f z : ℝ) : ℂ)) =
      fun z => E.weight z.1 * (E.jt (z.2 (Fin.last (r + 2)), ∑ j, z.2 j) * ∏ j, E.lw j (z.2 j)) :=
    funext fun z => SectionLink.linkWeight_eq (D := D.skeleton) c (fun s hg hκ =>
      SectionLink.cutoffs_one (D := D.skeleton) h.total h1 h2 hδ hε hη hη' hlaws.support
        hlaws.window hlaws.joint_support s hg hκ) z
  rw [h5, ← hmodes, ← hjt]
  exact h3

/-- **The trace of a chain whose first front has a pole.** If the data satisfy the conditions for
the length `L`, then the trace of the chain is the value that the law of the total delay reads
from the value at the base point, up to rapid decay. -/
theorem Fits.reads (h : D.Fits L) (regular : ModelsRegular) : D.Reads L := by
  intro R' hR'
  obtain ⟨a, ρ, R, hρ, hR, ha, hn, hq, hunit, hclear⟩ := h.clear
  obtain ⟨ρ₁, hρ₁, hρ₁c, ⟨t₁, ht₁, hone₁⟩, δ₁, hδ₁, hfront⟩ := h.front
  obtain ⟨c, hc, hcx, δ₂, hδ₂, hpath⟩ := exists_layer_transport (isCompact_poleBox a ρ)
    (S := ({D.base} ×ˢ Icc 0 ρ : Set (Point × ℝ))) (isCompact_singleton.prod isCompact_Icc)
    ⟨(D.base, 0), rfl, le_rfl, hρ.le⟩ hR (M := layerPhase D.sign D.shift)
    (fun p hp => by
      obtain ⟨z, t⟩ := p
      obtain ⟨h1, h2⟩ := hp
      obtain rfl : z = D.base := h1
      exact (hclear t h2).freeze)
    h.dir_smooth (contDiff_layerPhase D.sign h.shift_smooth) hunit (min R' (min δ₁ R))
    (lt_min hR' (lt_min hδ₁ hR))
  rw [h.returns] at hpath
  refine ⟨c, fun j => IsAperture.mono (hc j) (min_le_left _ _), hcx, min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun c₀ c₁ h0 h1 h0s h1s r₁ f hf η₁ Φ hη₁ hΦ hΦb hbase => ?_⟩
  obtain ⟨κ₁, k1, k2, k3, t₂, ht₂, hone₂⟩ := exists_cutoff (0 : ℝ) hη₁
  let c' : Fin (r + 3) → Point → ℝ := Fin.cons c₀ (Fin.snoc (α := fun _ => Point → ℝ) c c₁)
  have c1 (j : Fin (r + 1)) : c' j.castSucc.succ = c j := by
    simp only [c', Fin.cons_succ, Fin.snoc_castSucc]
  have c2 : c' (Fin.last (r + 2)) = c₁ := by
    rw [← Fin.succ_last]
    simp only [c', Fin.cons_succ, Fin.snoc_last]
  have hball {u : Point → ℝ} (hu : tsupport u ⊆ Metric.ball D.base (min δ₁ δ₂)) :
      HasCompactSupport u ∧ ∀ y, u y ≠ 0 → ‖y - D.base‖ ≤ δ₂ := by
    refine ⟨(isCompact_closedBall D.base (min δ₁ δ₂)).of_isClosed_subset (isClosed_tsupport _)
      (hu.trans Metric.ball_subset_closedBall), fun y hy => ?_⟩
    have h2 := hu (subset_tsupport _ hy)
    rw [Metric.mem_ball, dist_eq_norm] at h2
    exact h2.le.trans (min_le_right _ _)
  have hcs (j) : ContDiff ℝ ∞ (c' j) ∧ HasCompactSupport (c' j) := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j
    · exact ⟨h0, (hball h0s).1⟩
    · rw [Fin.succ_last, c2]
      exact ⟨h1, (hball h1s).1⟩
    · rw [c1]
      exact ⟨(hc j).1, (hc j).2.1⟩
  have hfirst : tsupport (c' (0 : Fin (r + 2)).succ) ⊆
      Metric.ball (D.center 0) (min R' (min δ₁ R)) := by
    have h3 := (hc 0).2.2.1
    rw [← c1] at h3
    exact h3
  let t := min (t₁ / (3 * (r + 1))) (min t₂ δ₂)
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have ht : 0 < t := lt_min (by positivity) (lt_min ht₂ hδ₂)
  have ht3 : t * (3 * (r + 1)) ≤ t₁ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hrt : (r + 1) * t ≤ t₁ / 3 := by linarith
  have ht4 : t ≤ t₁ / 3 := (le_mul_of_one_le_left ht.le (by
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hrt
  refine ⟨t, ht, fun δ ε η hδ hε hη κ ρ' g hlaws => ?_⟩
  exact h.rapidDecay_chain regular ⟨hρ₁, hρ₁c⟩ hfront (c := c') hcs
    (hfirst.trans (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    (h0s.trans (Metric.ball_subset_ball (min_le_left _ _))) hρ ha hn hq
    (by simpa only [c1] using hpath) (hball h0s).2
    (fun y hy => (hball h1s).2 y (by rwa [c2] at hy))
    (fun y hy => (hclear 0 ⟨le_rfl, hρ.le⟩).2.1 y (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) (hfirst (subset_tsupport _ hy))))
    hf (κ₁ := κ₁) ⟨k1, k2⟩ (η₁ := η₁)
    (k3.trans fun s hs => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hs
      exact ⟨hs.1.le, hs.2.le⟩)
    hΦ hΦb (by rw [c2]; exact hbase)
    (t₁ := t₁) (t₂ := t₂) hone₁ (fun s hs => hone₂ s (by rwa [Real.dist_eq]))
    ((mul_le_mul_of_nonneg_left hδ hr1.le).trans hrt)
    (hδ.trans ((min_le_right _ _).trans (min_le_right _ _))) (hε.trans ht4) (hη.trans ht4)
    (hη.trans ((min_le_right _ _).trans (min_le_left _ _))) hlaws

end EndLink

end HearingTetrahedra.Wave.RowEvaluation
