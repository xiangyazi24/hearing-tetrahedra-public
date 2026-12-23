import HearingTetrahedra.StrictTie.RootCurve
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Separation.Hausdorff

/-!
# Ordered root branches on the complete heat-level interval

The level function has a minimum, a maximum and a minimum whenever the heat quartic has a
nondegenerate four-root level.  The inverse restrictions of the level function are the four
continuous root branches on the complete level interval.
-/

noncomputable section

namespace HearingTetrahedra.StrictTie

open scoped BigOperators

/-- The inverse of a strictly monotone function restricted to a set, extended
by zero outside the image. -/
def monotoneInverse (f : ℝ → ℝ) (s T : Set ℝ) (hf : StrictMonoOn f s)
    (hT : f '' s = T) (y : ℝ) : ℝ := by
  classical
  exact if hy : y ∈ T then
    ((hf.orderIso f s).trans (OrderIso.setCongr _ _ hT)).symm ⟨y, hy⟩ else 0

/-- The restricted inverse belongs to the source set on the target. -/
theorem monotoneInverse_mem {f : ℝ → ℝ} {s T : Set ℝ} (hf : StrictMonoOn f s)
    {hT : f '' s = T} {y : ℝ} (hy : y ∈ T) : monotoneInverse f s T hf hT y ∈ s := by
  simp only [monotoneInverse, dif_pos hy]
  exact (((hf.orderIso f s).trans (OrderIso.setCongr _ _ hT)).symm ⟨y, hy⟩).property

/-- A restricted inverse is a right inverse on its image interval. -/
theorem monotoneInverse_apply {f : ℝ → ℝ} {s T : Set ℝ} (hf : StrictMonoOn f s)
    {hT : f '' s = T} {y : ℝ} (hy : y ∈ T) : f (monotoneInverse f s T hf hT y) = y := by
  simp only [monotoneInverse, dif_pos hy]
  exact congrArg Subtype.val
    (((hf.orderIso f s).trans (OrderIso.setCongr _ _ hT)).apply_symm_apply ⟨y, hy⟩)

/-- A restricted monotone inverse is continuous on an order-topology target
interval, including all its finite endpoints. -/
theorem continuousOn_monotoneInverse {f : ℝ → ℝ} {s T : Set ℝ} [OrderTopology s]
    [OrderTopology T] (hf : StrictMonoOn f s) (hT : f '' s = T) :
    ContinuousOn (monotoneInverse f s T hf hT) T := by
  rw [continuousOn_iff_continuous_domRestrict]
  let E := (hf.orderIso f s).trans (OrderIso.setCongr _ _ hT)
  have hc := continuous_subtype_val.comp E.symm.continuous
  apply hc.congr
  rintro ⟨y, hy⟩
  simp only [monotoneInverse, dif_pos hy, Set.domRestrict, E, Function.comp_apply]

/-- Differentiability of a restricted inverse when its target contains a
neighborhood and the original derivative is nonzero. -/
theorem differentiableAt_monotoneInverse {f f' : ℝ → ℝ} {s T : Set ℝ}
    [OrderTopology s] [OrderTopology T] (hf : StrictMonoOn f s) (hT : f '' s = T)
    {y : ℝ} (hy : y ∈ T) (hnhds : T ∈ nhds y) (hder : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hne : f' (monotoneInverse f s T hf hT y) ≠ 0) :
    DifferentiableAt ℝ (monotoneInverse f s T hf hT) y := by
  have hc : ContinuousAt (monotoneInverse f s T hf hT) y :=
    (continuousOn_monotoneInverse hf hT y hy).continuousAt hnhds
  have heq : f ∘ monotoneInverse f s T hf hT =ᶠ[nhds y] id := by
    filter_upwards [hnhds] with z hz
    exact monotoneInverse_apply hf hz
  exact (HasDerivAt.of_comp_left hc (hder _ (monotoneInverse_mem hf hy))
    (hasDerivAt_id y) hne heq).differentiableAt

/-- The heat quartic is the product of four linear factors supplied by any
strictly ordered quadruple of its roots. -/
theorem heatQuartic_eq_prod_of_strict_roots {U B t : ℝ} {x : Fin 4 → ℝ}
    (hx : StrictMono x) (hroot : ∀ i, heatQuartic U B t (x i) = 0) (z : ℝ) :
    heatQuartic U B t z = ∏ i, (z - x i) := by
  let P : Polynomial ℝ := Polynomial.X ^ 4 - Polynomial.X ^ 3 +
    Polynomial.C t * Polynomial.X ^ 2 - Polynomial.C (t + U - B) * Polynomial.X + Polynomial.C U
  have hPm : P.Monic := by dsimp [P]; monicity!
  have hPn : P.natDegree = 4 := by dsimp [P]; compute_degree!
  have hPe (w : ℝ) : P.eval w = heatQuartic U B t w := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, heatQuartic]
  let S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = 4 := by
    change (Finset.univ.image x).card = 4
    rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ]
    rfl
  have hroots : ∀ w ∈ S, P.eval w = 0 := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    rw [hPe]
    exact hroot i
  have hre : P.roots = S.val := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    hroots (by omega) hPm.ne_zero
  have hp : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm (by
      rw [hre]
      change S.card = P.natDegree
      rw [hcard, hPn])
  have hp' : P = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
    rw [← hp, hre]
    change (((Finset.univ.val.map x).dedup.map fun a => Polynomial.X - Polynomial.C a).prod =
      (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (x i)).prod)
    rw [Multiset.dedup_map_of_injective hx.injective, (Finset.univ.nodup).dedup,
      Multiset.map_map]
    rfl
  rw [← hPe, hp']
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Multiply the heat level by minus one on any set. -/
theorem hasDerivAt_neg_heatLevel (U B x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => -heatLevel U B y) (-heatLevelFirst U B x) x :=
  (hasDerivAt_heatLevelFirst U B x hx).neg

/-- The negative level on any set is strictly monotone exactly when the
original level is strictly antitone. -/
theorem strictMonoOn_neg_heatLevel {U B : ℝ} {s : Set ℝ}
    (h : StrictAntiOn (heatLevel U B) s) : StrictMonoOn (fun x => -heatLevel U B x) s := by
  intro x hx y hy hxy
  exact neg_lt_neg (h hx hy hxy)

/-- The critical points and monotone arcs used to construct the ordered heat
root branches. -/
structure HeatLevelArcData (U B : ℝ) where
  /-- First minimum. -/
  p : ℝ
  /-- Intervening maximum. -/
  q : ℝ
  /-- Last minimum. -/
  r : ℝ
  /-- The first minimum lies in the unit interval. -/
  p_mem : p ∈ Set.Ioo (0 : ℝ) 1
  /-- The maximum lies in the unit interval. -/
  q_mem : q ∈ Set.Ioo (0 : ℝ) 1
  /-- The last minimum lies in the unit interval. -/
  r_mem : r ∈ Set.Ioo (0 : ℝ) 1
  /-- The critical points are ordered. -/
  p_lt_q : p < q
  /-- The maximum precedes the last minimum. -/
  q_lt_r : q < r
  /-- The first critical point is stationary. -/
  p_critical : heatLevelFirst U B p = 0
  /-- The intervening critical point is stationary. -/
  q_critical : heatLevelFirst U B q = 0
  /-- The last critical point is stationary. -/
  r_critical : heatLevelFirst U B r = 0
  /-- These points came from a four-root level. -/
  critical : HasThreeLevelCriticalPoints U B
  /-- The left outer arc decreases. -/
  left_anti : StrictAntiOn (heatLevel U B) (Set.Ioc 0 p)
  /-- The left middle arc increases. -/
  middle_left_mono : StrictMonoOn (heatLevel U B) (Set.Icc p q)
  /-- The right middle arc decreases. -/
  middle_right_anti : StrictAntiOn (heatLevel U B) (Set.Icc q r)
  /-- The right outer arc increases. -/
  right_mono : StrictMonoOn (heatLevel U B) (Set.Ico r 1)
  /-- Derivative sign on the left outer arc. -/
  left_neg : ∀ x ∈ Set.Ioo 0 p, heatLevelFirst U B x < 0
  /-- Derivative sign on the left middle arc. -/
  middle_left_pos : ∀ x ∈ Set.Ioo p q, 0 < heatLevelFirst U B x
  /-- Derivative sign on the right middle arc. -/
  middle_right_neg : ∀ x ∈ Set.Ioo q r, heatLevelFirst U B x < 0
  /-- Derivative sign on the right outer arc. -/
  right_pos : ∀ x ∈ Set.Ioo r 1, 0 < heatLevelFirst U B x

/-- Three critical points bundle into the data of their four monotone arcs. -/
theorem nonempty_heatLevelArcData {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h3 : HasThreeLevelCriticalPoints U B) : Nonempty (HeatLevelArcData U B) := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1, ha, hml, hmr, hrr,
    hl, hsl, hsr, hrgt⟩ := exists_heatLevel_arcs hU hB h3
  exact ⟨⟨p, q, r, hp, hq, hr, hpq, hqr, hp1, hq1, hr1, h3, ha, hml, hmr, hrr,
    hl, hsl, hsr, hrgt⟩⟩

/-- Every critical point on the arcs is one of their three endpoints. -/
theorem eq_critical_of_arcData {U B x : ℝ} (D : HeatLevelArcData U B)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx0 : heatLevelFirst U B x = 0) :
    x = D.p ∨ x = D.q ∨ x = D.r := by
  rcases lt_trichotomy x D.p with h | h | h
  · exact ((ne_of_lt (D.left_neg x ⟨hx.1, h⟩)) hx0).elim
  · exact Or.inl h
  rcases lt_trichotomy x D.q with hq | hq | hq
  · exact ((ne_of_gt (D.middle_left_pos x ⟨h, hq⟩)) hx0).elim
  · exact Or.inr (Or.inl hq)
  rcases lt_trichotomy x D.r with hr | hr | hr
  · exact ((ne_of_lt (D.middle_right_neg x ⟨hq, hr⟩)) hx0).elim
  · exact Or.inr (Or.inr hr)
  · exact ((ne_of_gt (D.right_pos x ⟨hr, hx.2⟩)) hx0).elim

/-- A four-root level either is degenerate or has sorted adjacent critical
points equipped with their root bounds and strict-gap locations. -/
theorem degenerate_or_key_points {U B t : ℝ} (h : HasFourHeatRoots U B t) :
    HasDegenerateLevelPoint U B t ∨
      ∃ y : Fin 4 → ℝ, (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧ Monotone y ∧
        (∀ i, heatLevel U B (y i) = t) ∧
        ∃ c0 c1 c2 : ℝ, c0 ∈ Set.Ioo (0 : ℝ) 1 ∧ c1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          c2 ∈ Set.Ioo (0 : ℝ) 1 ∧ c0 ∈ Set.Icc (y 0) (y 1) ∧
          c1 ∈ Set.Icc (y 1) (y 2) ∧ c2 ∈ Set.Icc (y 2) (y 3) ∧
          heatLevelFirst U B c0 = 0 ∧ heatLevelFirst U B c1 = 0 ∧
          heatLevelFirst U B c2 = 0 ∧ c0 < c1 ∧ c1 < c2 ∧
          (y 0 < y 1 → y 0 < c0 ∧ c0 < y 1) ∧
          (y 1 < y 2 → y 1 < c1 ∧ c1 < y 2) ∧
          (y 2 < y 3 → y 2 < c2 ∧ c2 < y 3) := by
  obtain ⟨x, hx, hfactor⟩ := h
  let y := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hmem : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i => hx (Tuple.sort x i)
  have hfacy : ∀ z, heatQuartic U B t z = ∏ j, (z - y j) := by
    intro z
    rw [hfactor]
    exact (Equiv.prod_comp (Tuple.sort x) (fun j => z - x j)).symm
  have hlevel : ∀ i, heatLevel U B (y i) = t := by
    intro i
    apply (HearingTetrahedra.StrictTie.quartic_root_iff U B t (y i) (hmem i)).mp
    change heatQuartic U B t (y i) = 0
    rw [hfacy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (y i))
  have h01 := hy (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hy (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hy (show (2 : Fin 4) ≤ 3 by decide)
  have hD01 (h0 : y 0 = y 1) (h1 : y 1 = y 2) : HasDegenerateLevelPoint U B t := by
    have hcube : ∀ z, heatQuartic U B t z = (z - y 0) ^ 3 * (z - y 3) := by
      intro z
      rw [hfacy]
      simp only [Fin.prod_univ_four, ← h0, ← h1]
      ring
    have hs := heatQuarticXSecond_eq_zero_of_cube hcube
    have hf := heatLevelFirst_eq_zero_of_duplicate
      (show (0 : Fin 4) ≠ 1 by decide) h0 (hmem 0) hfacy
    rw [heatQuarticXSecond_eq_level U B t (y 0) (hmem 0), hlevel 0, hf] at hs
    simp only [sub_self, mul_zero, zero_add] at hs
    refine ⟨y 0, hmem 0, hlevel 0, hf, (mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero (ne_of_gt (hmem 0).1) (sub_ne_zero.mpr (Ne.symm (ne_of_lt (hmem 0).2))))⟩
  have hD12 (h1 : y 1 = y 2) (h2 : y 2 = y 3) : HasDegenerateLevelPoint U B t := by
    have hcube : ∀ z, heatQuartic U B t z = (z - y 0) * (z - y 1) ^ 3 := by
      intro z
      rw [hfacy]
      simp only [Fin.prod_univ_four, ← h1, ← h2]
      ring
    have hs := heatQuarticXSecond_eq_zero_of_cube (d := y 1) (l := y 0) (fun z => by
      rw [hcube]
      ring)
    have hf := heatLevelFirst_eq_zero_of_duplicate
      (show (1 : Fin 4) ≠ 2 by decide) h1 (hmem 1) hfacy
    rw [heatQuarticXSecond_eq_level U B t (y 1) (hmem 1), hlevel 1, hf] at hs
    simp only [sub_self, mul_zero, zero_add] at hs
    refine ⟨y 1, hmem 1, hlevel 1, hf, (mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero (ne_of_gt (hmem 1).1) (sub_ne_zero.mpr (Ne.symm (ne_of_lt (hmem 1).2))))⟩
  by_cases hA : y 0 = y 1 ∧ y 1 = y 2
  · exact Or.inl (hD01 hA.1 hA.2)
  by_cases hB : y 1 = y 2 ∧ y 2 = y 3
  · exact Or.inl (hD12 hB.1 hB.2)
  apply Or.inr
  obtain ⟨c0, hc0, hc0mem, hc0zero, hc0strict⟩ :=
    exists_critical_between_roots (show (0 : Fin 4) ≠ 1 by decide) hmem hlevel hfacy h01
  obtain ⟨c1, hc1, hc1mem, hc1zero, hc1strict⟩ :=
    exists_critical_between_roots (show (1 : Fin 4) ≠ 2 by decide) hmem hlevel hfacy h12
  obtain ⟨c2, hc2, hc2mem, hc2zero, hc2strict⟩ :=
    exists_critical_between_roots (show (2 : Fin 4) ≠ 3 by decide) hmem hlevel hfacy h23
  have hc01 : c0 < c1 := by
    rcases h01.eq_or_lt with heq | hlt
    · have hlt : y 1 < y 2 := lt_of_le_of_ne h12 (fun h => hA ⟨heq, h⟩)
      exact hc0.2.trans_lt ((hc1strict hlt).1)
    · exact (hc0strict hlt).2.trans_le hc1.1
  have hc12 : c1 < c2 := by
    rcases h12.eq_or_lt with heq | hlt
    · have hlt : y 2 < y 3 := lt_of_le_of_ne h23 (fun h => hB ⟨heq, h⟩)
      exact hc1.2.trans_lt ((hc2strict hlt).1)
    · exact (hc1strict hlt).2.trans_le hc2.1
  exact ⟨y, hmem, hy, hlevel, c0, c1, c2, hc0mem, hc1mem, hc2mem, hc0, hc1, hc2,
    hc0zero, hc1zero, hc2zero, hc01, hc12, hc0strict, hc1strict, hc2strict⟩

/-- Three ordered points lying in a fixed ordered three-point set coincide
with it in order. -/
theorem ordered_three_eq {a b c u v w : ℝ} (hab : a < b) (hbc : b < c)
    (huv : u < v) (hvw : v < w) (ha : a = u ∨ a = v ∨ a = w)
    (hb : b = u ∨ b = v ∨ b = w) (hc : c = u ∨ c = v ∨ c = w) :
    a = u ∧ b = v ∧ c = w := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> try {simp} <;> linarith

/-- Every four-root level lies between the two outer minima and the maximum
of its critical arc data. -/
theorem mem_levelInterval_arcData {U B t : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) (h : HasFourHeatRoots U B t) :
    t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q) := by
  rcases degenerate_or_key_points h with hd | hk
  · exact (not_degenerate_of_threeCritical hU hB D.critical hd).elim
  obtain ⟨y, hymem, hy, hlevel, c0, c1, c2, hc0mem, hc1mem, hc2mem,
    hc0, hc1, hc2, hc0zero, hc1zero, hc2zero, hc01, hc12, hg0, hg1, hg2⟩ := hk
  have hc0' := eq_critical_of_arcData D hc0mem hc0zero
  have hc1' := eq_critical_of_arcData D hc1mem hc1zero
  have hc2' := eq_critical_of_arcData D hc2mem hc2zero
  rcases ordered_three_eq hc01 hc12 D.p_lt_q D.q_lt_r hc0' hc1' hc2' with ⟨rfl, rfl, rfl⟩
  have hleft : heatLevel U B D.p ≤ t := by
    rcases (hy (show (0 : Fin 4) ≤ 1 by decide)).eq_or_lt with heq | hlt
    · have hpy : D.p = y 0 := le_antisymm (by simpa only [← heq] using hc0.2) hc0.1
      exact le_of_eq (by rw [hpy, hlevel 0])
    · have hs := hg0 hlt
      have hle := D.left_anti ⟨(hymem 0).1, hs.1.le⟩ ⟨D.p_mem.1, le_rfl⟩ hs.1
      rw [hlevel 0] at hle
      exact hle.le
  have hright : heatLevel U B D.r ≤ t := by
    rcases (hy (show (2 : Fin 4) ≤ 3 by decide)).eq_or_lt with heq | hlt
    · have hpy : D.r = y 3 := le_antisymm hc2.2 (by simpa only [← heq] using hc2.1)
      exact le_of_eq (by rw [hpy, hlevel 3])
    · have hs := hg2 hlt
      have hle := D.right_mono ⟨le_rfl, D.r_mem.2⟩ ⟨hs.2.le, (hymem 3).2⟩ hs.2
      rw [hlevel 3] at hle
      exact hle.le
  have hmiddle : t ≤ heatLevel U B D.q := by
    rcases (hy (show (1 : Fin 4) ≤ 2 by decide)).eq_or_lt with heq | hlt
    · have hpy : D.q = y 1 := le_antisymm (by simpa only [← heq] using hc1.2) hc1.1
      exact le_of_eq (by rw [hpy, hlevel 1])
    · have hs := hg1 hlt
      have hle := D.middle_right_anti ⟨le_rfl, D.q_lt_r.le⟩ ⟨hs.2.le, hc2.1⟩ hs.2
      rw [hlevel 2] at hle
      exact hle.le
  exact ⟨max_le hleft hright, hmiddle⟩

/-- The negative left outer arc has the expected lower-bounded image. -/
theorem image_neg_leftArc {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) :
    (fun x => -heatLevel U B x) '' Set.Ioc 0 D.p = Set.Iic (-heatLevel U B D.p) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp : D.p ∈ Set.Ioc (0 : ℝ) D.p := ⟨D.p_mem.1, le_rfl⟩
    exact neg_le_neg (D.left_anti.antitoneOn hx hp hx.2)
  · intro hy
    change y ≤ -heatLevel U B D.p at hy
    have ht : heatLevel U B D.p ≤ -y := by simpa only [neg_neg] using neg_le_neg hy
    obtain ⟨x, hx, hRx⟩ := surjOn_heatLevel_leftArc hU hB D.p_mem ht
    exact ⟨x, hx, by change -heatLevel U B x = y; rw [hRx]; simp⟩

/-- The left middle arc has its closed critical-value interval as image. -/
theorem image_middleLeftArc {U B : ℝ} (D : HeatLevelArcData U B) :
    heatLevel U B '' Set.Icc D.p D.q = Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) := by
  have hc : ContinuousOn (heatLevel U B) (Set.Icc D.p D.q) := fun x hx =>
    (hasDerivAt_heatLevelFirst U B x ⟨D.p_mem.1.trans_le hx.1,
      hx.2.trans_lt D.q_mem.2⟩).continuousAt.continuousWithinAt
  exact hc.image_Icc_of_monotoneOn D.p_lt_q.le D.middle_left_mono.monotoneOn

/-- The negated right middle arc has its closed critical-value interval as
image. -/
theorem image_neg_middleRightArc {U B : ℝ} (D : HeatLevelArcData U B) :
    (fun x => -heatLevel U B x) '' Set.Icc D.q D.r =
      Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) := by
  have hc : ContinuousOn (fun x => -heatLevel U B x) (Set.Icc D.q D.r) := fun x hx =>
    (hasDerivAt_neg_heatLevel U B x ⟨D.q_mem.1.trans_le hx.1,
      hx.2.trans_lt D.r_mem.2⟩).continuousAt.continuousWithinAt
  exact hc.image_Icc_of_monotoneOn D.q_lt_r.le
    (strictMonoOn_neg_heatLevel D.middle_right_anti).monotoneOn

/-- The right outer arc has the expected lower-bounded image. -/
theorem image_rightArc {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) : heatLevel U B '' Set.Ico D.r 1 = Set.Ici (heatLevel U B D.r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hr : D.r ∈ Set.Ico D.r (1 : ℝ) := ⟨le_rfl, D.r_mem.2⟩
    exact D.right_mono.monotoneOn hr hx hx.1
  · intro hy
    obtain ⟨x, hx, hRx⟩ := surjOn_heatLevel_rightArc hU hB D.r_mem hy
    exact ⟨x, hx, hRx⟩

/-- The four inverse branches on the common level interval, with outer
decreasing arcs represented by the negative level function. -/
def arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B) (D : HeatLevelArcData U B) :
    Fin 4 → ℝ → ℝ := fun i t => ![
      monotoneInverse (fun x => -heatLevel U B x) (Set.Ioc 0 D.p)
        (Set.Iic (-heatLevel U B D.p)) (strictMonoOn_neg_heatLevel D.left_anti)
        (image_neg_leftArc hU hB D) (-t),
      monotoneInverse (heatLevel U B) (Set.Icc D.p D.q)
        (Set.Icc (heatLevel U B D.p) (heatLevel U B D.q)) D.middle_left_mono
        (image_middleLeftArc D) t,
      monotoneInverse (fun x => -heatLevel U B x) (Set.Icc D.q D.r)
        (Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r))
        (strictMonoOn_neg_heatLevel D.middle_right_anti) (image_neg_middleRightArc D) (-t),
      monotoneInverse (heatLevel U B) (Set.Ico D.r 1) (Set.Ici (heatLevel U B D.r))
        D.right_mono (image_rightArc hU hB D) t] i

/-- Every inverse heat-root branch is continuous on the common closed level
interval, including collisions at its endpoints. -/
theorem continuousOn_arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) (i : Fin 4) :
    ContinuousOn (arcRoots hU hB D i)
      (Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r))
      (heatLevel U B D.q)) : heatLevel U B D.p ≤ t := (le_max_left _ _).trans ht.1
  have hr (t : ℝ) (ht : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r))
      (heatLevel U B D.q)) : heatLevel U B D.r ≤ t := (le_max_right _ _).trans ht.1
  fin_cases i
  · exact (continuousOn_monotoneInverse (strictMonoOn_neg_heatLevel D.left_anti)
      (image_neg_leftArc hU hB D)).comp continuousOn_neg (fun t ht => neg_le_neg (hp t ht))
  · exact (continuousOn_monotoneInverse D.middle_left_mono (image_middleLeftArc D)).comp
      continuousOn_id (fun t ht => ⟨hp t ht, ht.2⟩)
  · exact (continuousOn_monotoneInverse (strictMonoOn_neg_heatLevel D.middle_right_anti)
      (image_neg_middleRightArc D)).comp continuousOn_neg
      (fun t ht => ⟨neg_le_neg ht.2, neg_le_neg (hr t ht)⟩)
  · exact (continuousOn_monotoneInverse D.right_mono (image_rightArc hU hB D)).comp
      continuousOn_id (fun t ht => hr t ht)

/-- Every inverse branch takes values in the open unit interval. -/
theorem arcRoots_mem {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ}
    (ht : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q))
    (i : Fin 4) : arcRoots hU hB D i t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : heatLevel U B D.p ≤ t := (le_max_left _ _).trans ht.1
  have hr : heatLevel U B D.r ≤ t := (le_max_right _ _).trans ht.1
  fin_cases i
  · have h := monotoneInverse_mem (hT := image_neg_leftArc hU hB D)
      (strictMonoOn_neg_heatLevel D.left_anti)
      (hy := show -t ∈ Set.Iic (-heatLevel U B D.p) from neg_le_neg hp)
    exact ⟨h.1, h.2.trans_lt D.p_mem.2⟩
  · have h := monotoneInverse_mem (hT := image_middleLeftArc D) D.middle_left_mono
      (hy := show t ∈ Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) from ⟨hp, ht.2⟩)
    exact ⟨D.p_mem.1.trans_le h.1, h.2.trans_lt D.q_mem.2⟩
  · have h := monotoneInverse_mem (hT := image_neg_middleRightArc D)
      (strictMonoOn_neg_heatLevel D.middle_right_anti)
      (hy := show -t ∈ Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) from
        ⟨neg_le_neg ht.2, neg_le_neg hr⟩)
    exact ⟨D.q_mem.1.trans_le h.1, h.2.trans_lt D.r_mem.2⟩
  · have h := monotoneInverse_mem (hT := image_rightArc hU hB D) D.right_mono
      (hy := show t ∈ Set.Ici (heatLevel U B D.r) from hr)
    exact ⟨D.r_mem.1.trans_le h.1, h.2⟩

/-- Evaluating the heat level on any inverse root recovers its level. -/
theorem heatLevel_arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ}
    (ht : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q))
    (i : Fin 4) : heatLevel U B (arcRoots hU hB D i t) = t := by
  have hp : heatLevel U B D.p ≤ t := (le_max_left _ _).trans ht.1
  have hr : heatLevel U B D.r ≤ t := (le_max_right _ _).trans ht.1
  fin_cases i
  · exact neg_injective (monotoneInverse_apply (hT := image_neg_leftArc hU hB D)
      (strictMonoOn_neg_heatLevel D.left_anti)
      (hy := show -t ∈ Set.Iic (-heatLevel U B D.p) from neg_le_neg hp))
  · exact monotoneInverse_apply (hT := image_middleLeftArc D) D.middle_left_mono
      (hy := show t ∈ Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) from ⟨hp, ht.2⟩)
  · exact neg_injective (monotoneInverse_apply (hT := image_neg_middleRightArc D)
      (strictMonoOn_neg_heatLevel D.middle_right_anti)
      (hy := show -t ∈ Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) from
        ⟨neg_le_neg ht.2, neg_le_neg hr⟩))
  · exact monotoneInverse_apply (hT := image_rightArc hU hB D) D.right_mono
      (hy := show t ∈ Set.Ici (heatLevel U B D.r) from hr)

/-- Interior roots have strict order and lie strictly between every adjacent
pair of critical locations. -/
theorem arcRoots_order_of_mem_Ioo {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ} (ht : t ∈ Set.Ioo
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) :
    arcRoots hU hB D 0 t < D.p ∧ D.p < arcRoots hU hB D 1 t ∧
      arcRoots hU hB D 1 t < D.q ∧ D.q < arcRoots hU hB D 2 t ∧
      arcRoots hU hB D 2 t < D.r ∧ D.r < arcRoots hU hB D 3 t := by
  have hp : heatLevel U B D.p < t := (le_max_left _ _).trans_lt ht.1
  have hr : heatLevel U B D.r < t := (le_max_right _ _).trans_lt ht.1
  have h0 := monotoneInverse_mem (hT := image_neg_leftArc hU hB D)
      (strictMonoOn_neg_heatLevel D.left_anti)
    (hy := show -t ∈ Set.Iic (-heatLevel U B D.p) from neg_le_neg hp.le)
  have h1 := monotoneInverse_mem (hT := image_middleLeftArc D) D.middle_left_mono
    (hy := show t ∈ Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) from ⟨hp.le, ht.2.le⟩)
  have h2 := monotoneInverse_mem (hT := image_neg_middleRightArc D)
      (strictMonoOn_neg_heatLevel D.middle_right_anti)
    (hy := show -t ∈ Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) from
      ⟨neg_le_neg ht.2.le, neg_le_neg hr.le⟩)
  have h3 := monotoneInverse_mem (hT := image_rightArc hU hB D) D.right_mono
    (hy := show t ∈ Set.Ici (heatLevel U B D.r) from hr.le)
  have ht2 : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r))
      (heatLevel U B D.q) := ⟨ht.1.le, ht.2.le⟩
  have h0lt : arcRoots hU hB D 0 t < D.p := (D.left_anti.lt_iff_gt
    ⟨D.p_mem.1, le_rfl⟩ h0).mp (by
      have hi := monotoneInverse_apply (hT := image_neg_leftArc hU hB D)
        (strictMonoOn_neg_heatLevel D.left_anti)
        (hy := show -t ∈ Set.Iic (-heatLevel U B D.p) from neg_le_neg hp.le)
      have hn := neg_lt_neg hp
      rw [← hi] at hn
      exact neg_lt_neg_iff.mp hn)
  have hp1 : D.p < arcRoots hU hB D 1 t := (D.middle_left_mono.lt_iff_lt
    ⟨le_rfl, D.p_lt_q.le⟩ h1).mp (by
      have hi := monotoneInverse_apply (hT := image_middleLeftArc D) D.middle_left_mono
        (hy := show t ∈ Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) from ⟨hp.le, ht.2.le⟩)
      rw [← hi] at hp
      exact hp)
  have h1q : arcRoots hU hB D 1 t < D.q := (D.middle_left_mono.lt_iff_lt h1
    ⟨D.p_lt_q.le, le_rfl⟩).mp (by
      have hi := monotoneInverse_apply (hT := image_middleLeftArc D) D.middle_left_mono
        (hy := show t ∈ Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) from ⟨hp.le, ht.2.le⟩)
      have hs := ht.2
      rw [← hi] at hs
      exact hs)
  have hq2 : D.q < arcRoots hU hB D 2 t := (D.middle_right_anti.lt_iff_gt h2
    ⟨le_rfl, D.q_lt_r.le⟩).mp (by
      have hi := monotoneInverse_apply (hT := image_neg_middleRightArc D)
        (strictMonoOn_neg_heatLevel D.middle_right_anti)
        (hy := show -t ∈ Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) from
          ⟨neg_le_neg ht.2.le, neg_le_neg hr.le⟩)
      have hn := neg_lt_neg ht.2
      rw [← hi] at hn
      exact neg_lt_neg_iff.mp hn)
  have h2r : arcRoots hU hB D 2 t < D.r := (D.middle_right_anti.lt_iff_gt
    ⟨D.q_lt_r.le, le_rfl⟩ h2).mp (by
      have hi := monotoneInverse_apply (hT := image_neg_middleRightArc D)
        (strictMonoOn_neg_heatLevel D.middle_right_anti)
        (hy := show -t ∈ Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) from
          ⟨neg_le_neg ht.2.le, neg_le_neg hr.le⟩)
      have hn := neg_lt_neg hr
      rw [← hi] at hn
      exact neg_lt_neg_iff.mp hn)
  have hr3 : D.r < arcRoots hU hB D 3 t := (D.right_mono.lt_iff_lt
    ⟨le_rfl, D.r_mem.2⟩ h3).mp (by
      have hi := monotoneInverse_apply (hT := image_rightArc hU hB D) D.right_mono
        (hy := show t ∈ Set.Ici (heatLevel U B D.r) from hr.le)
      rw [← hi] at hr
      exact hr)
  exact ⟨h0lt, hp1, h1q, hq2, h2r, hr3⟩

/-- The ordered root tuple is strictly monotone at every interior level. -/
theorem strictMono_arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ} (ht : t ∈ Set.Ioo
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) :
    StrictMono (fun i => arcRoots hU hB D i t) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := arcRoots_order_of_mem_Ioo hU hB D ht
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact h0.trans h1
  · exact h2.trans h3
  · exact h4.trans h5

/-- Every inverse heat-root branch is differentiable at an interior level. -/
theorem differentiableAt_arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ} (ht : t ∈ Set.Ioo
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) (i : Fin 4) :
    DifferentiableAt ℝ (arcRoots hU hB D i) t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := arcRoots_order_of_mem_Ioo hU hB D ht
  have hp : heatLevel U B D.p < t := (le_max_left _ _).trans_lt ht.1
  have hr : heatLevel U B D.r < t := (le_max_right _ _).trans_lt ht.1
  have ht2 : t ∈ Set.Icc (max (heatLevel U B D.p) (heatLevel U B D.r))
      (heatLevel U B D.q) := ⟨ht.1.le, ht.2.le⟩
  have hneg : DifferentiableAt ℝ (fun t : ℝ => -t) t := (hasDerivAt_id t).neg.differentiableAt
  fin_cases i
  · have hn : Set.Iic (-heatLevel U B D.p) ∈ nhds (-t) := by
      filter_upwards [isOpen_Iio.mem_nhds (neg_lt_neg hp)] with z hz using
        Set.mem_Iic.mpr (Set.mem_Iio.mp hz).le
    have hd := differentiableAt_monotoneInverse (strictMonoOn_neg_heatLevel D.left_anti)
      (image_neg_leftArc hU hB D) (hy := neg_le_neg hp.le) hn
      (fun x hx => hasDerivAt_neg_heatLevel U B x ⟨hx.1, hx.2.trans_lt D.p_mem.2⟩)
      (neg_ne_zero.mpr (D.left_neg _ ⟨(arcRoots_mem hU hB D ht2 0).1, h0⟩).ne)
    exact hd.comp t hneg
  · have hn : Set.Icc (heatLevel U B D.p) (heatLevel U B D.q) ∈ nhds t := by
      filter_upwards [Ioo_mem_nhds hp ht.2] with z hz using ⟨hz.1.le, hz.2.le⟩
    exact differentiableAt_monotoneInverse D.middle_left_mono (image_middleLeftArc D)
      (hy := ⟨hp.le, ht.2.le⟩) hn
      (fun x hx => hasDerivAt_heatLevelFirst U B x ⟨D.p_mem.1.trans_le hx.1,
        hx.2.trans_lt D.q_mem.2⟩)
      (D.middle_left_pos _ ⟨h1, h2⟩).ne'
  · have hn : Set.Icc (-heatLevel U B D.q) (-heatLevel U B D.r) ∈ nhds (-t) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_neg ht.2) (neg_lt_neg hr)] with z hz using
        ⟨hz.1.le, hz.2.le⟩
    have hd := differentiableAt_monotoneInverse
      (strictMonoOn_neg_heatLevel D.middle_right_anti) (image_neg_middleRightArc D)
      (hy := ⟨neg_le_neg ht.2.le, neg_le_neg hr.le⟩) hn
      (fun x hx => hasDerivAt_neg_heatLevel U B x ⟨D.q_mem.1.trans_le hx.1,
        hx.2.trans_lt D.r_mem.2⟩)
      (neg_ne_zero.mpr (D.middle_right_neg _ ⟨h3, h4⟩).ne)
    exact hd.comp t hneg
  · have hn : Set.Ici (heatLevel U B D.r) ∈ nhds t := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz using
        Set.mem_Ici.mpr (Set.mem_Ioi.mp hz).le
    exact differentiableAt_monotoneInverse D.right_mono (image_rightArc hU hB D)
      (hy := hr.le) hn
      (fun x hx => hasDerivAt_heatLevelFirst U B x ⟨D.r_mem.1.trans_le hx.1, hx.2⟩)
      (D.right_pos _ ⟨h5, (arcRoots_mem hU hB D ht2 3).2⟩).ne'

/-- The quartic factors into the four inverse branches at every level in the
closed interval. -/
theorem factor_arcRoots {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) {t : ℝ} (ht : t ∈ Set.Icc
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) (z : ℝ) :
    heatQuartic U B t z = ∏ i, (z - arcRoots hU hB D i t) := by
  have hpq : heatLevel U B D.p < heatLevel U B D.q := D.middle_left_mono
    ⟨le_rfl, D.p_lt_q.le⟩ ⟨D.p_lt_q.le, le_rfl⟩ D.p_lt_q
  have hrq : heatLevel U B D.r < heatLevel U B D.q := D.middle_right_anti
    ⟨le_rfl, D.q_lt_r.le⟩ ⟨D.q_lt_r.le, le_rfl⟩ D.q_lt_r
  have hab : max (heatLevel U B D.p) (heatLevel U B D.r) < heatLevel U B D.q :=
    max_lt hpq hrq
  have hfacOpen : Set.EqOn (fun s => heatQuartic U B s z)
      (fun s => ∏ j, (z - arcRoots hU hB D j s))
      (Set.Ioo (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q)) := by
    intro s hs
    apply heatQuartic_eq_prod_of_strict_roots (strictMono_arcRoots hU hB D hs)
    intro i
    exact (HearingTetrahedra.StrictTie.quartic_root_iff U B s (arcRoots hU hB D i s)
      (arcRoots_mem hU hB D ⟨hs.1.le, hs.2.le⟩ i)).mpr
      (heatLevel_arcRoots hU hB D ⟨hs.1.le, hs.2.le⟩ i)
  apply hfacOpen.of_subset_closure (by unfold heatQuartic; fun_prop)
    (by
      apply continuousOn_finsetProd
      intro j hj
      exact continuousOn_const.sub (continuousOn_arcRoots hU hB D j))
    Set.Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact ht

/-- The complete ordered root curve determined by the critical arc data. -/
def arcHeatRootCurve {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) : HeatRootCurve U B
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q) where
  root i t := arcRoots hU hB D i t
  root_cont := continuousOn_arcRoots hU hB D
  root_mem _ ht := arcRoots_mem hU hB D ht
  root_strict _ ht := strictMono_arcRoots hU hB D ht
  root_diff _ ht := differentiableAt_arcRoots hU hB D ht
  factor _ ht := factor_arcRoots hU hB D ht

/-- The critical arc data determine precisely the complete four-root interval. -/
def completeHeatRootCurveOfArcData {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (D : HeatLevelArcData U B) : CompleteHeatRootCurve U B
      (max (heatLevel U B D.p) (heatLevel U B D.r)) (heatLevel U B D.q) where
  toHeatRootCurve := arcHeatRootCurve hU hB D
  level_iff _ := Iff.intro
    (fun ht => HeatRootCurve.hasFourHeatRoots (arcHeatRootCurve hU hB D) ht)
    (fun ht => mem_levelInterval_arcData hU hB D ht)

/-- Four heat roots determine a complete ordered root curve on their entire
level interval. -/
theorem exists_complete_heatRootCurve {U B : ℝ} (hU : 0 < U) (hB : 0 < B)
    (h : ∃ t, HasFourHeatRoots U B t) :
    ∃ a b, Nonempty (CompleteHeatRootCurve U B a b) := by
  obtain ⟨t, ht⟩ := h
  rcases three_critical_or_degenerate ht with h3 | hd
  · obtain ⟨D⟩ := nonempty_heatLevelArcData hU hB h3
    exact ⟨max (heatLevel U B D.p) (heatLevel U B D.r), heatLevel U B D.q,
      ⟨completeHeatRootCurveOfArcData hU hB D⟩⟩
  · exact ⟨t, t, ⟨CompleteHeatRootCurve.ofDegenerate hU hB ht hd⟩⟩

end HearingTetrahedra.StrictTie
