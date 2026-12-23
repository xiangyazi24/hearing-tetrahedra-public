import HearingTetrahedra.Wave.OrbitCover.BandAverageStep
import HearingTetrahedra.Wave.RowEvaluation.BandPieceAverage

/-!
# The average of the unfolded weight of a band

The unfolded weight of a band is, after summation over the powers of the glide, the law of the
delays times one minus the weights of the end sections, over the strip of the band. Its average
over the translations in the plane and over the reflections is the law times the length times
the width that the end sections leave. The identity holds near every straight tuple, not only at
the straight tuples.
-/

noncomputable section

open Filter MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation
open HearingTetrahedra.Wave.OrbitCover

namespace HearingTetrahedra.Wave.RowEvaluation

variable {m : ℕ} {G : Point ≃ᵃⁱ[ℝ] Point} {E : OrthonormalBasis (Fin 3) ℝ Point} {p : Point}
  {L w : ℝ}

/-- An end section in the coordinates of the band: a longitudinal step and a transverse profile
that is one near one end of the strip `[0, w]` and vanishes near the other end. -/
structure StripEnd (w : ℝ) where
  /-- The longitudinal step. -/
  step : StepProfile
  /-- The transverse profile. -/
  profile : ℝ → ℝ
  /-- The end is `w` if this is true, and `0` otherwise. -/
  top : Bool
  /-- The radius of the plateau. -/
  inner : ℝ
  /-- The radius of the support. -/
  outer : ℝ
  /-- The profile is continuous. -/
  continuous : Continuous profile
  /-- The plateau has positive length. -/
  inner_pos : 0 < inner
  /-- The support stays away from the other end. -/
  outer_le : inner + outer ≤ w
  /-- The profile is one near the end. -/
  one : ∀ t, |t| ≤ inner → profile t = 1
  /-- The profile vanishes away from the end. -/
  zero : ∀ t, outer ≤ |t| → profile t = 0

/-- The distance from the end. -/
def StripEnd.across (X : StripEnd w) (Y : ℝ) : ℝ := if X.top then w - Y else Y

/-- The transverse mass inside the strip. -/
def StripEnd.mass (X : StripEnd w) : ℝ := ∫ t in Ioi 0, X.profile t

/-- The sign of the first order change of the mass under a translation. -/
def StripEnd.slope (X : StripEnd w) : ℝ := if X.top then 1 else -1

theorem StripEnd.outer_nonneg (X : StripEnd w) : 0 ≤ X.outer := by
  by_contra h
  have h1 := X.zero 0 (by rw [abs_zero]; exact (not_le.mp h).le)
  rw [X.one 0 (by rw [abs_zero]; exact X.inner_pos.le)] at h1
  exact one_ne_zero h1

/-- The mass inside the strip after a small translation. -/
theorem StripEnd.integral_across (X : StripEnd w) {d : ℝ} (hd : |d| ≤ X.inner) :
    ∫ Y in 0..w, X.profile (X.across (Y + d)) = X.mass + X.slope * d := by
  have hi (a b : ℝ) : IntervalIntegrable X.profile volume a b := X.continuous.intervalIntegrable _ _
  have hd' := abs_le.mp hd
  have ho := X.outer_nonneg
  have hw := X.outer_le
  -- the integral from any small point to any point beyond the support
  have key (a b : ℝ) (ha : |a| ≤ X.inner) (hb : X.outer ≤ b) :
      ∫ t in a..b, X.profile t = X.mass - a := by
    have h0 : ∫ t in 0..b, X.profile t = X.mass := by
      have hb0 : 0 ≤ b := ho.trans hb
      rw [intervalIntegral.integral_of_le hb0, StripEnd.mass]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun t ht => ht.1) fun t ht => ?_).symm
      have h1 : b < t := by
        by_contra h
        exact ht.2 ⟨ht.1, not_lt.mp h⟩
      exact X.zero t ((hb.trans h1.le).trans (le_abs_self t))
    have h1 : ∫ t in 0..a, X.profile t = a := by
      have h2 : EqOn X.profile (fun _ => 1) (uIcc 0 a) := fun t ht => by
        refine X.one t (le_trans ?_ ha)
        have h3 := abs_sub_left_of_mem_uIcc ht
        simpa using h3
      rw [intervalIntegral.integral_congr h2]
      simp
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a), h0, h1]
  by_cases ht : X.top = true
  · simp only [StripEnd.across, StripEnd.slope, ht, if_true]
    have h1 : (fun Y => X.profile (w - (Y + d))) = fun Y => X.profile ((w - d) - Y) := by
      funext Y
      congr 1
      ring
    rw [h1, intervalIntegral.integral_comp_sub_left (fun t => X.profile t) (w - d), sub_zero,
      show w - d - w = -d by ring, key _ _ (by rwa [abs_neg]) (by linarith)]
    ring
  · simp only [StripEnd.across, StripEnd.slope, ht]
    simp only [Bool.false_eq_true, if_false]
    rw [intervalIntegral.integral_comp_add_right (fun t => X.profile t), zero_add,
      key _ _ hd (by linarith)]
    simp
    ring

/-- The periodized increment of a step at two moved positions. -/
theorem periodizedIncrement_add (H : StepProfile) (L a b S : ℝ) :
    periodizedIncrement H L (a + S) (b + S) 0 = periodizedIncrement H L a b S := by
  unfold periodizedIncrement stepIncrement
  refine tsum_congr fun r => ?_
  congr 2 <;> ring

/-- The periodized increment is continuous over one period. -/
theorem continuousOn_periodizedIncrement (H : StepProfile) (hL : 0 < L) (a b : ℝ) :
    ContinuousOn (periodizedIncrement H L a b) (uIcc 0 L) := by
  obtain ⟨N, hN⟩ :=
    exists_large_multiple hL (|a| + |b| + |H.left| + |H.right| + 2 * L + 1)
  have hm : max a b ≤ |a| + |b| :=
    max_le (by linarith [le_abs_self a, abs_nonneg b])
      (by linarith [le_abs_self b, abs_nonneg a])
  have hn : -(|a| + |b|) ≤ min a b :=
    le_min (by linarith [neg_abs_le a, abs_nonneg b])
      (by linarith [neg_abs_le b, abs_nonneg a])
  have h1 : Continuous fun S => ∑ r ∈ translateBlock N, stepIncrement H a b (S + (r : ℝ) * L) :=
    continuous_finsetSum _ fun r _ => (continuous_stepIncrement H a b).comp (by fun_prop)
  refine h1.continuousOn.congr fun S hS => ?_
  rw [uIcc_of_le hL.le] at hS
  exact periodizedIncrement_eq_block H hL
    (by linarith [hS.2, neg_abs_le H.left, abs_nonneg H.right])
    (by linarith [hS.1, le_abs_self H.right, abs_nonneg H.left])

/-- An integral over the line as an integral over one period of the sum over the translates. -/
theorem integral_eq_integral_block {g : ℝ → ℂ} (hg : Continuous g) (hL : 0 < L) {N : ℕ}
    (hN : ∀ S, g S ≠ 0 → |S| < N * L) :
    ∫ S, g S = ∫ S in 0..L, ∑ r ∈ translateBlock N, g (S + (r : ℝ) * L) := by
  let a : ℕ → ℝ := fun k => ((k : ℝ) - (N : ℝ)) * L
  have hsum (f : ℤ → ℂ) : ∑ r ∈ translateBlock N, f r =
      ∑ k ∈ Finset.range (2 * N), f ((k : ℤ) - (N : ℤ)) := by
    rw [translateBlock, Finset.sum_map]
    rfl
  have hshift (k : ℕ) : (∫ S in 0..L, g (S + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * L)) =
      ∫ S in a k..a (k + 1), g S := by
    rw [intervalIntegral.integral_comp_add_right]
    push_cast
    have h : L + ((k : ℝ) - (N : ℝ)) * L = a (k + 1) := by
      simp only [a]
      push_cast
      ring
    rw [zero_add, h]
  have hi (r : ℤ) : IntervalIntegrable (fun S => g (S + (r : ℝ) * L)) volume 0 L :=
    (hg.comp (by fun_prop : Continuous fun S : ℝ => S + (r : ℝ) * L)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun r _ => hi r, hsum,
    Finset.sum_congr rfl fun k _ => hshift k,
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hg.intervalIntegrable _ _]
  have h0 : a 0 = -(N * L) := by simp [a]
  have h1 : a (2 * N) = N * L := by
    simp only [a]
    push_cast
    ring
  have hNL : 0 ≤ (N : ℝ) * L := by positivity
  rw [h0, h1, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun S hS => ?_).symm
  by_contra h
  have h2 := abs_lt.mp (hN S h)
  exact hS ⟨h2.1, h2.2.le⟩

/-- The tuple moved by the power `r` of the glide. -/
def glideTuple (G : Point ≃ᵃⁱ[ℝ] Point) (r : ℤ) (z : MarkedPoint m) : MarkedPoint m :=
  (fun j => (G ^ r) (z.1 j), z.2)

/-- One minus the weights of the end sections, summed over the powers of the glide. The gap after
the last mark ends at the image of the first mark under the glide. -/
def stripWeight {ι : Type*} [Fintype ι] (X : ι → StripEnd w) (G : Point ≃ᵃⁱ[ℝ] Point)
    (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (L : ℝ) (x : Fin (m + 1) → Point) : ℝ :=
  1 - ∑ α, ∑ j, periodizedIncrement (X α).step L ⟪x j - p, E 0⟫
    ⟪closedMotions m G j (x (j + 1)) - p, E 0⟫ 0 * (X α).profile ((X α).across ⟪x j - p, E 1⟫)

private theorem inner_shift (x : Point) (v : ℝ × ℝ) :
    ⟪x + bandShift E v - p, E 0⟫ = ⟪x - p, E 0⟫ + v.1 ∧
      ⟪x + bandShift E v - p, E 1⟫ = ⟪x - p, E 1⟫ + v.2 := by
  have h := bandCoord_add E p x v
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The motion of a gap commutes with the translations in the plane. -/
theorem IsGlide.closedMotions_shift (h : IsGlide G E p L) (j : Fin (m + 1)) (x : Point)
    (v : ℝ × ℝ) : closedMotions m G j (x + bandShift E v) =
      closedMotions m G j x + bandShift E v := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [closedMotions_last, h.apply_shift]
  · rw [closedMotions_castSucc]
    rfl

/-- The longitudinal coordinate after a motion of the band. -/
theorem IsGlide.along_apply (h : IsGlide G E p L) (x : Point) :
    ⟪G x - p, E 0⟫ = ⟪x - p, E 0⟫ + L := by
  have h1 : G x - p = L • E 0 + G.linearIsometryEquiv (x - p) := by
    have h2 : G x = G p + G.linearIsometryEquiv (x - p) := by rw [← isometry_add, add_sub_cancel]
    rw [h2, h.base]
    abel
  have h3 : ⟪G.linearIsometryEquiv (x - p), E 0⟫ = ⟪x - p, E 0⟫ := by
    conv_lhs => rw [← h.along]
    exact G.linearIsometryEquiv.inner_map_map _ _
  rw [h1, inner_add_left, real_inner_smul_left, h3, frame_inner, if_pos rfl]
  ring

/-- The longitudinal increments of a tuple add up to the length. -/
theorem IsGlide.sum_along (h : IsGlide G E p L) (x : Fin (m + 1) → Point) :
    ∑ j, (⟪closedMotions m G j (x (j + 1)) - p, E 0⟫ - ⟪x j - p, E 0⟫) = L := by
  have h1 (j : Fin (m + 1)) : ⟪closedMotions m G j (x (j + 1)) - p, E 0⟫ =
      ⟪x (j + 1) - p, E 0⟫ + if j = Fin.last m then L else 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [closedMotions_last, h.along_apply, if_pos rfl]
    · rw [closedMotions_castSucc, if_neg (Fin.castSucc_lt_last j).ne, add_zero]
      rfl
  have h2 : ∑ j : Fin (m + 1), ⟪x (j + 1) - p, E 0⟫ = ∑ j, ⟪x j - p, E 0⟫ :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun j => ⟪x j - p, E 0⟫
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, h2]
  simp

/-- The first order term of the average before the reflection. -/
def stripDrift {ι : Type*} [Fintype ι] (X : ι → StripEnd w) (G : Point ≃ᵃⁱ[ℝ] Point)
    (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (x : Fin (m + 1) → Point) : ℝ :=
  ∑ α, ∑ j, (⟪closedMotions m G j (x (j + 1)) - p, E 0⟫ - ⟪x j - p, E 0⟫) *
    ((X α).slope * ⟪x j - p, E 1⟫)

/-- **The integral over one period of the strip.** -/
theorem IsGlide.integral_stripWeight {ι : Type*} [Fintype ι] (h : IsGlide G E p L) (hL : 0 < L)
    (X : ι → StripEnd w) (x : Fin (m + 1) → Point)
    (hx : ∀ α j, |⟪x j - p, E 1⟫| ≤ (X α).inner) :
    ∫ S in 0..L, ∫ Y in 0..w, stripWeight X G E p L (shiftTuple E x (S, Y)) =
      L * (w - ∑ α, (X α).mass) - stripDrift X G E p x := by
  let a (j : Fin (m + 1)) : ℝ := ⟪x j - p, E 0⟫
  let b (j : Fin (m + 1)) : ℝ := ⟪closedMotions m G j (x (j + 1)) - p, E 0⟫
  let d (j : Fin (m + 1)) : ℝ := ⟪x j - p, E 1⟫
  have h1 (S Y : ℝ) : stripWeight X G E p L (shiftTuple E x (S, Y)) =
      1 - ∑ α, ∑ j, periodizedIncrement (X α).step L (a j) (b j) S *
        (X α).profile ((X α).across (Y + d j)) := by
    unfold stripWeight
    congr 1
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [shiftTuple]
    rw [h.closedMotions_shift, (inner_shift _ _).1, (inner_shift _ _).1, (inner_shift _ _).2,
      periodizedIncrement_add, add_comm Y]
  have hprof (α : ι) (j : Fin (m + 1)) :
      Continuous fun Y => (X α).profile ((X α).across (Y + d j)) := by
    refine (X α).continuous.comp ?_
    unfold StripEnd.across
    split <;> fun_prop
  have h2 (S : ℝ) : ∫ Y in 0..w, stripWeight X G E p L (shiftTuple E x (S, Y)) =
      w - ∑ α, ∑ j, periodizedIncrement (X α).step L (a j) (b j) S *
        ((X α).mass + (X α).slope * d j) := by
    have c1 (α : ι) (j : Fin (m + 1)) : Continuous fun Y =>
        periodizedIncrement (X α).step L (a j) (b j) S *
          (X α).profile ((X α).across (Y + d j)) := continuous_const.mul (hprof α j)
    have c2 (α : ι) : Continuous fun Y => ∑ j, periodizedIncrement (X α).step L (a j) (b j) S *
        (X α).profile ((X α).across (Y + d j)) := continuous_finsetSum _ fun j _ => c1 α j
    have c3 : Continuous fun Y => ∑ α, ∑ j, periodizedIncrement (X α).step L (a j) (b j) S *
        (X α).profile ((X α).across (Y + d j)) := continuous_finsetSum _ fun α _ => c2 α
    simp only [h1]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (c3.intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum fun α _ => (c2 α).intervalIntegrable _ _]
    congr 1
    · simp
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (c1 α j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, (X α).integral_across (hx α j)]
  have hper (α : ι) (j : Fin (m + 1)) : IntervalIntegrable (fun S =>
      periodizedIncrement (X α).step L (a j) (b j) S * ((X α).mass + (X α).slope * d j))
        volume 0 L :=
    ((continuousOn_periodizedIncrement (X α).step hL _ _).mul
      continuousOn_const).intervalIntegrable
  have hsum (α : ι) : IntervalIntegrable (fun S => ∑ j,
      periodizedIncrement (X α).step L (a j) (b j) S * ((X α).mass + (X α).slope * d j))
        volume 0 L :=
    (continuousOn_finsetSum _ fun j _ =>
      (continuousOn_periodizedIncrement (X α).step hL _ _).mul
        continuousOn_const).intervalIntegrable
  have hsum' : IntervalIntegrable (fun S => ∑ α, ∑ j,
      periodizedIncrement (X α).step L (a j) (b j) S * ((X α).mass + (X α).slope * d j))
        volume 0 L :=
    (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_periodizedIncrement (X α).step hL _ _).mul
        continuousOn_const).intervalIntegrable
  simp only [h2]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hsum',
    intervalIntegral.integral_finsetSum fun α _ => hsum α]
  have h3 (α : ι) : ∫ S in 0..L, ∑ j, periodizedIncrement (X α).step L (a j) (b j) S *
      ((X α).mass + (X α).slope * d j) =
        L * (X α).mass + ∑ j, (b j - a j) * ((X α).slope * d j) := by
    rw [intervalIntegral.integral_finsetSum fun j _ => hper α j]
    have h4 (j : Fin (m + 1)) : ∫ S in 0..L, periodizedIncrement (X α).step L (a j) (b j) S *
        ((X α).mass + (X α).slope * d j) =
          (b j - a j) * (X α).mass + (b j - a j) * ((X α).slope * d j) := by
      rw [intervalIntegral.integral_mul_const, integral_periodizedIncrement _ hL]
      ring
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, ← Finset.sum_mul,
      h.sum_along x]
  rw [Finset.sum_congr rfl fun α _ => h3 α, Finset.sum_add_distrib, ← Finset.mul_sum, stripDrift]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- A weight that does not change under the reflection of the normal coordinate sees the glide as
the translation by the length. -/
theorem IsGlide.weight_zpow (h : IsGlide G E p L) {U : MarkedPoint m → ℂ}
    (hU : ∀ z : MarkedPoint m, U (fun j => bandMirror E p 2 (z.1 j), z.2) = U z) (r : ℤ)
    (z : MarkedPoint m) : U (glideTuple G r z) = U (shiftTuple E z.1 ((r : ℝ) * L, 0), z.2) := by
  have hG (x : Point) : G x = bandMirror E p 2 x + bandShift E (L, 0) := by
    have h1 : G x = G p + G.linearIsometryEquiv (x - p) := by rw [← isometry_add, add_sub_cancel]
    have h2 : x - p = ⟪x - p, E 0⟫ • E 0 + ⟪x - p, E 1⟫ • E 1 + ⟪x - p, E 2⟫ • E 2 := by
      have h3 := E.sum_repr (x - p)
      rw [Fin.sum_univ_three] at h3
      simp only [E.repr_apply_apply, real_inner_comm] at h3
      exact h3.symm
    have h4 : G.linearIsometryEquiv (x - p) = (x - p) - (2 * ⟪x - p, E 2⟫) • E 2 := by
      conv_lhs => rw [h2]
      conv_rhs => rw [h2]
      simp only [map_add, map_smul, h.along, h.across, h.normal, inner_add_left,
        real_inner_smul_left, frame_inner]
      simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, mul_zero, mul_one, zero_add,
        smul_neg, two_mul, add_smul]
      abel
    rw [h1, h4, h.base, bandMirror, bandShift]
    simp only [zero_smul, add_zero]
    abel
  have hmove (z : MarkedPoint m) (v : ℝ × ℝ) :
      U (shiftTuple E (fun j => G (z.1 j)) v, z.2) = U (shiftTuple E z.1 ((L, 0) + v), z.2) := by
    rw [← hU (shiftTuple E z.1 ((L, 0) + v), z.2)]
    congr 2
    funext j
    simp only [shiftTuple]
    rw [hG]
    have h5 : bandMirror E p 2 (z.1 j + bandShift E ((L, 0) + v)) =
        bandMirror E p 2 (z.1 j) + bandShift E ((L, 0) + v) := by
      have h6 : ⟪z.1 j + bandShift E ((L, 0) + v) - p, E 2⟫ = ⟪z.1 j - p, E 2⟫ := by
        have h7 : z.1 j + bandShift E ((L, 0) + v) - p =
            (z.1 j - p) + (((L, 0) + v).1 • E 0 + ((L, 0) + v).2 • E 1) := by
          rw [bandShift]
          abel
        rw [h7, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          frame_inner, frame_inner, if_neg (by decide), if_neg (by decide)]
        ring
      rw [bandMirror, bandMirror, h6]
      abel
    rw [h5]
    simp only [bandShift, Prod.fst_add, Prod.snd_add, add_smul, zero_smul]
    abel
  have hstep (r : ℤ) (z : MarkedPoint m) :
      glideTuple G (r + 1) z = glideTuple G r (fun j => G (z.1 j), z.2) := by
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [glideTuple, zpow_add_one]
    rfl
  induction r using Int.induction_on generalizing z with
  | zero =>
    have h1 : glideTuple G 0 z = z := by
      refine Prod.ext (funext fun j => ?_) rfl
      simp only [glideTuple, zpow_zero]
      rfl
    have h2 : shiftTuple E z.1 (((0 : ℤ) : ℝ) * L, 0) = z.1 := by
      funext j
      simp [shiftTuple, bandShift]
    rw [h1, h2]
  | succ i ih =>
    rw [hstep, ih, hmove]
    congr 3
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add]
    push_cast
    ring
  | pred i ih =>
    have h1 : z = (fun j => G ((G.symm) (z.1 j)), z.2) :=
      Prod.ext (funext fun j => (G.apply_symm_apply _).symm) rfl
    have h2 := ih (fun j => G.symm (z.1 j), z.2)
    have h3 := hstep (-(i : ℤ) - 1) (fun j => G.symm (z.1 j), z.2)
    rw [sub_add_cancel] at h3
    simp only [AffineIsometryEquiv.apply_symm_apply] at h3
    rw [h3] at h2
    have h4 := hmove (fun j => G.symm (z.1 j), z.2) (((-(i : ℤ) - 1 : ℤ) : ℝ) * L, 0)
    simp only [AffineIsometryEquiv.apply_symm_apply] at h4
    refine h2.trans (Eq.trans ?_ h4.symm)
    congr 3
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add]
    push_cast
    ring

/-- The reflection of the normal coordinate commutes with the powers of the glide. -/
theorem IsGlide.zpow_mirror (h : IsGlide G E p L) (r : ℤ) (x : Point) :
    (G ^ r) (bandMirror E p 2 x) = bandMirror E p 2 ((G ^ r) x) := by
  have h1 : Commute G (bandMirrorIso E p 2) := by
    refine AffineIsometryEquiv.ext fun x => ?_
    change G (bandMirrorIso E p 2 x) = bandMirrorIso E p 2 (G x)
    rw [bandMirrorIso_apply, bandMirrorIso_apply]
    exact h.apply_mirror (by decide) (σ := -1) (by norm_num) (by rw [h.normal, neg_one_smul]) x
  have h2 := congrArg (fun f : Point ≃ᵃⁱ[ℝ] Point => f x) (h1.zpow_left r).eq
  change (G ^ r) (bandMirrorIso E p 2 x) = bandMirrorIso E p 2 ((G ^ r) x) at h2
  rwa [bandMirrorIso_apply, bandMirrorIso_apply] at h2

/-- The reflection of a coordinate changes only this coordinate. -/
theorem inner_bandMirror (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) (i j : Fin 3) :
    ⟪bandMirror E p i x - p, E j⟫ = if i = j then -⟪x - p, E j⟫ else ⟪x - p, E j⟫ := by
  have h : bandMirror E p i x - p = (x - p) - (2 * ⟪x - p, E i⟫) • E i := by
    rw [bandMirror]
    abel
  rw [h, inner_sub_left, real_inner_smul_left, frame_inner]
  split_ifs with hij
  · subst hij
    ring
  · ring

/-- The reflection of a coordinate is an involution. -/
theorem bandMirror_bandMirror (E : OrthonormalBasis (Fin 3) ℝ Point) (p x : Point) (i : Fin 3) :
    bandMirror E p i (bandMirror E p i x) = x := by
  have h := inner_bandMirror E p x i i
  rw [if_pos rfl] at h
  rw [bandMirror, h, bandMirror]
  module

/-- The reflection of a coordinate is continuous. -/
theorem continuous_bandMirror (E : OrthonormalBasis (Fin 3) ℝ Point) (p : Point) (i : Fin 3) :
    Continuous (bandMirror E p i) := by
  unfold bandMirror
  fun_prop

/-- The motions of the gaps commute with a reflection that commutes with the glide. -/
theorem closedMotions_mirror {i : Fin 3}
    (h : ∀ x, G (bandMirror E p i x) = bandMirror E p i (G x)) (j : Fin (m + 1)) (x : Point) :
    closedMotions m G j (bandMirror E p i x) = bandMirror E p i (closedMotions m G j x) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [closedMotions_last, h]
  · rw [closedMotions_castSucc]
    rfl

/-- **The average of the unfolded weight of a band.** Near every tuple on a straight line in the
strip, the weight summed over the powers of the glide is the law of the delays times one minus the
weights of the end sections. Outside the strip and at its two ends the sum is zero. Then the
average is the law times the length times the remaining width. -/
theorem IsGlide.bandAverage_of_strip {ι : Type*} [Fintype ι] (h : IsGlide G E p L) (hL : 0 < L)
    (hw : 0 ≤ w) {W : MarkedPoint m → ℂ} (hW : JointTest W) {Θ : (Fin (m + 1) → ℝ) → ℝ}
    (X : ι → StripEnd w) {z : MarkedPoint m} (hz : ∀ j, z.1 j = p + markTime z.2 j • E 0)
    (hin : ∀ v : ℝ × ℝ, v.2 ∈ Icc 0 w → ∀ᶠ z' in 𝓝 ((shiftTuple E z.1 v, z.2) : MarkedPoint m),
      ∀ᶠ N : ℕ in atTop, ∑ r ∈ translateBlock N, W (glideTuple G r z') =
        (Θ z'.2 : ℂ) * (stripWeight X G E p L z'.1 : ℂ))
    (hout : ∀ v : ℝ × ℝ, v.2 ∉ Ioo 0 w →
      ∀ᶠ z' in 𝓝 ((shiftTuple E z.1 v, z.2) : MarkedPoint m),
        ∀ᶠ N : ℕ in atTop, ∑ r ∈ translateBlock N, W (glideTuple G r z') = 0) :
    bandAverage E p W =ᶠ[𝓝 z] fun z =>
      ((L * (w - ∑ α, (X α).mass) : ℝ) : ℂ) * (Θ z.2 : ℂ) := by
  have hm2 : ∀ x, G (bandMirror E p 2 x) = bandMirror E p 2 (G x) :=
    h.apply_mirror (by decide) (σ := -1) (by norm_num) (by rw [h.normal, neg_one_smul])
  have hm1 : ∀ x, G (bandMirror E p 1 x) = bandMirror E p 1 (G x) :=
    h.apply_mirror (by decide) (σ := 1) (by norm_num) (by rw [h.across, one_smul])
  let U : MarkedPoint m → ℂ := mirrorAverage E p 2 W
  have hU : JointTest U := (mirrorAverage_facts hW E p 2).1
  have hUm (z : MarkedPoint m) : U (fun j => bandMirror E p 2 (z.1 j), z.2) = U z := by
    simp only [U, mirrorAverage, bandMirror_bandMirror]
    ring
  let M (i : Fin 3) (z : MarkedPoint m) : MarkedPoint m := (fun j => bandMirror E p i (z.1 j), z.2)
  have hMc (i : Fin 3) : Continuous (M i) := by
    have := continuous_bandMirror E p i
    fun_prop
  let shift (z : MarkedPoint m) (v : ℝ × ℝ) : MarkedPoint m := (shiftTuple E z.1 v, z.2)
  have hsc : Continuous fun q : MarkedPoint m × (ℝ × ℝ) => shift q.1 q.2 := by
    have := continuous_bandShift E
    change Continuous fun q : MarkedPoint m × (ℝ × ℝ) =>
      ((fun j => q.1.1 j + bandShift E q.2, q.1.2) : MarkedPoint m)
    fun_prop
  -- the reflections fix the straight tuple
  have hinz (j : Fin (m + 1)) (i : Fin 3) (hi : i ≠ 0) : ⟪z.1 j - p, E i⟫ = 0 := by
    rw [hz, add_sub_cancel_left, real_inner_smul_left, frame_inner, if_neg hi.symm, mul_zero]
  have hMz : M 1 z = z := by
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [M, bandMirror, hinz j 1 (by decide), mul_zero, zero_smul, sub_zero]
  have hMsz (v : ℝ × ℝ) : M 2 (shift z v) = shift z v := by
    refine Prod.ext (funext fun j => ?_) rfl
    have h1 : ⟪z.1 j + bandShift E v - p, E 2⟫ = 0 := by
      rw [show z.1 j + bandShift E v - p = (z.1 j - p) + (v.1 • E 0 + v.2 • E 1) by
        rw [bandShift]; abel, inner_add_left, inner_add_left, hinz j 2 (by decide),
        real_inner_smul_left, real_inner_smul_left, frame_inner, frame_inner,
        if_neg (by decide), if_neg (by decide)]
      ring
    simp only [M, shift, shiftTuple, bandMirror, h1, mul_zero, zero_smul, sub_zero]
  -- the germs of the weight with the reflection of the normal coordinate
  have hsum (N : ℕ) (y : MarkedPoint m) : ∑ r ∈ translateBlock N, U (glideTuple G r y) =
      (1 / 2 : ℂ) * (∑ r ∈ translateBlock N, W (glideTuple G r y) +
        ∑ r ∈ translateBlock N, W (glideTuple G r (M 2 y))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [U, mirrorAverage, M, glideTuple, h.zpow_mirror]
  have hstripM (y : MarkedPoint m) :
      stripWeight X G E p L (M 2 y).1 = stripWeight X G E p L y.1 := by
    simp only [stripWeight, M, closedMotions_mirror hm2, inner_bandMirror]
    rfl
  have hin' (v : ℝ × ℝ) (hv : v.2 ∈ Icc 0 w) : ∀ᶠ y in 𝓝 (shift z v), ∀ᶠ N : ℕ in atTop,
      ∑ r ∈ translateBlock N, U (glideTuple G r y) =
        (Θ y.2 : ℂ) * (stripWeight X G E p L y.1 : ℂ) := by
    have h1 : Tendsto (M 2) (𝓝 (shift z v)) (𝓝 (shift z v)) := by
      have := (hMc 2).tendsto (shift z v)
      rwa [hMsz] at this
    filter_upwards [hin v hv, h1.eventually (hin v hv)] with y hy hy'
    filter_upwards [hy, hy'] with N hN hN'
    rw [hsum, hN, hN', hstripM]
    change _ * (_ + (Θ y.2 : ℂ) * _) = _
    ring
  have hout' (v : ℝ × ℝ) (hv : v.2 ∉ Ioo 0 w) : ∀ᶠ y in 𝓝 (shift z v), ∀ᶠ N : ℕ in atTop,
      ∑ r ∈ translateBlock N, U (glideTuple G r y) = 0 := by
    have h1 : Tendsto (M 2) (𝓝 (shift z v)) (𝓝 (shift z v)) := by
      have := (hMc 2).tendsto (shift z v)
      rwa [hMsz] at this
    filter_upwards [hout v hv, h1.eventually (hout v hv)] with y hy hy'
    filter_upwards [hy, hy'] with N hN hN'
    rw [hsum, hN, hN', add_zero, mul_zero]
  -- a bound for the translations that see the support
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ y ∈ tsupport U, ‖bandCoord E p (y.1 0)‖ ≤ B := by
    have h1 : Continuous fun y : MarkedPoint m => bandCoord E p (y.1 0) :=
      (contDiff_bandCoord E p).continuous.comp ((continuous_apply 0).comp continuous_fst)
    obtain ⟨B, hB⟩ := (hU.2.isCompact.image h1).isBounded.exists_norm_le
    exact ⟨B, fun y hy => hB _ ⟨y, hy, rfl⟩⟩
  let C : ℝ := max (B + 1) w
  have hCw : w ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := hw.trans hCw
  obtain ⟨N, hN⟩ := exists_large_multiple hL C
  have hbound (y : MarkedPoint m) (hy : ‖bandCoord E p (y.1 0)‖ < 1) (v : ℝ × ℝ)
      (hv : U (shift y v) ≠ 0) : |v.1| ≤ C ∧ |v.2| ≤ C := by
    have h1 := hB _ (subset_tsupport _ hv)
    simp only [shift, shiftTuple, bandCoord_add] at h1
    have h2 : ‖v‖ ≤ C := by
      calc ‖v‖ = ‖(bandCoord E p (y.1 0) + v) - bandCoord E p (y.1 0)‖ := by
            rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ B + 1 := by linarith
        _ ≤ C := le_max_left _ _
    exact ⟨(norm_fst_le v).trans h2, (norm_snd_le v).trans h2⟩
  -- uniform germs
  have huni {K : Set (ℝ × ℝ)} (hK : IsCompact K) {P : MarkedPoint m → Prop}
      (hP : ∀ v ∈ K, ∀ᶠ y in 𝓝 (shift z v), P y) : ∀ᶠ y in 𝓝 z, ∀ v ∈ K, P (shift y v) := by
    refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
    exact (hsc.tendsto (z, v)).eventually (hP v hv)
  have hA1 := huni (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 L ×ˢ Icc 0 w))
    fun v hv => hin' v hv.2
  have hA2 := huni ((isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)) :
    IsCompact (Icc 0 L ×ˢ (Icc (-C) 0 ∪ Icc w C))) fun v hv => hout' v fun h1 => by
      rcases hv.2 with h2 | h2
      · exact absurd h1.1 (not_lt.mpr h2.2)
      · exact absurd h1.2 (not_lt.mpr h2.1)
  have hA3 : ∀ᶠ y : MarkedPoint m in 𝓝 z, ‖bandCoord E p (y.1 0)‖ < 1 := by
    have h1 : Continuous fun y : MarkedPoint m => ‖bandCoord E p (y.1 0)‖ :=
      ((contDiff_bandCoord E p).continuous.comp ((continuous_apply 0).comp continuous_fst)).norm
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    have h2 : z.1 0 = p := by
      rw [hz, show markTime z.2 0 = 0 from
        Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i),
        zero_smul, add_zero]
    rw [h2]
    simp [bandCoord]
  have hA4 : ∀ᶠ y : MarkedPoint m in 𝓝 z, ∀ α j, |⟪y.1 j - p, E 1⟫| ≤ (X α).inner := by
    refine eventually_all.mpr fun α => eventually_all.mpr fun j => ?_
    have h1 : Continuous fun y : MarkedPoint m => |⟪y.1 j - p, E 1⟫| := by fun_prop
    have h2 : |⟪z.1 j - p, E 1⟫| < (X α).inner := by
      rw [hinz j 1 (by decide), abs_zero]
      exact (X α).inner_pos
    filter_upwards [h1.continuousAt.eventually_lt continuousAt_const h2] with y hy using hy.le
  -- the integral over the translations
  have hint : ∀ᶠ y in 𝓝 z, shiftIntegral E U y =
      (Θ y.2 : ℂ) * ((L * (w - ∑ α, (X α).mass) - stripDrift X G E p y.1 : ℝ) : ℂ) := by
    filter_upwards [hA1, hA2, hA3, hA4] with y h1 h2 h3 h4
    let F : ℝ × ℝ → ℂ := fun v => U (shift y v)
    have hF : ContDiff ℝ ∞ F := by
      refine hU.1.comp ?_
      change ContDiff ℝ ∞ fun v : ℝ × ℝ =>
        ((fun j => y.1 j + (v.1 • E 0 + v.2 • E 1), y.2) : MarkedPoint m)
      fun_prop
    have hFc : HasCompactSupport F := by
      refine HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (-C) C ×ˢ Icc (-C) C)) fun v hv => ?_
      by_contra hne
      have h5 := hbound y h3 v hne
      exact hv ⟨abs_le.mp h5.1, abs_le.mp h5.2⟩
    have hFi : Integrable F (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hF.continuous.integrable_of_hasCompactSupport hFc
    have hg : Continuous fun S => ∫ Y, F (S, Y) := (contDiff_fiberIntegral hF hFc).continuous
    have hslice (S : ℝ) : Integrable fun Y => F (S, Y) := by
      refine (hF.continuous.comp (Continuous.prodMk_right S)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-C) C)) fun Y hY => ?_
      by_contra hne
      exact hY (abs_le.mp (hbound y h3 (S, Y) hne).2)
    have hgs (S : ℝ) (hS : (∫ Y, F (S, Y)) ≠ 0) : |S| < N * L := by
      by_contra hne
      refine hS (integral_eq_zero_of_ae (ae_of_all _ fun Y => ?_))
      by_contra h5
      exact hne ((hbound y h3 (S, Y) h5).1.trans_lt hN)
    -- the sum over the translates
    have hterm (S Y : ℝ) (r : ℤ) :
        F (S + (r : ℝ) * L, Y) = U (glideTuple G r (shift y (S, Y))) := by
      rw [h.weight_zpow hUm]
      simp only [F, shift]
      congr 2
      funext j
      simp only [shiftTuple, bandShift, add_smul, zero_smul]
      abel
    have hblock (S : ℝ) (hS : S ∈ Icc 0 L) (Y : ℝ) (K : ℕ) (hK : N ≤ K) :
        ∑ r ∈ translateBlock K, U (glideTuple G r (shift y (S, Y))) =
          ∑ r ∈ translateBlock N, F (S + (r : ℝ) * L, Y) := by
      simp only [hterm]
      refine (Finset.sum_subset (fun r hr => ?_) fun r _ hr => ?_).symm
      · rw [mem_translateBlock] at hr ⊢
        omega
      · rw [← hterm]
        by_contra hne
        have h5 := abs_le.mp (hbound y h3 _ hne).1
        simp only at h5
        rw [mem_translateBlock] at hr
        by_cases h6 : -(N : ℤ) ≤ r
        · have h7 : (N : ℤ) ≤ r := by
            by_contra h8
            exact hr ⟨h6, not_le.mp h8⟩
          have h8 : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast h7
          have h9 := mul_le_mul_of_nonneg_right h8 hL.le
          linarith [hS.1]
        · have h7 : r + 1 ≤ -(N : ℤ) := by omega
          have h8 : (r : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast h7
          have h9 := mul_le_mul_of_nonneg_right h8 hL.le
          linarith [hS.2]
    have hval (S : ℝ) (hS : S ∈ Icc 0 L) (Y : ℝ) :
        ∑ r ∈ translateBlock N, F (S + (r : ℝ) * L, Y) =
          (Ioc 0 w).indicator (fun Y => (Θ y.2 : ℂ) *
            (stripWeight X G E p L (shiftTuple E y.1 (S, Y)) : ℂ)) Y := by
      by_cases hY : Y ∈ Ioc 0 w
      · rw [indicator_of_mem hY]
        obtain ⟨K, hK, hK'⟩ := ((h1 (S, Y) ⟨hS, hY.1.le, hY.2⟩).and
          (eventually_ge_atTop N)).exists
        rw [← hblock S hS Y K hK', hK]
      · rw [indicator_of_notMem hY]
        by_cases hYC : |Y| ≤ C
        · have h5 : Y ∈ Icc (-C) 0 ∪ Icc w C := by
            have h6 := abs_le.mp hYC
            by_cases h7 : 0 < Y
            · exact Or.inr ⟨by
                by_contra h8
                exact hY ⟨h7, (not_le.mp h8).le⟩, h6.2⟩
            · exact Or.inl ⟨h6.1, not_lt.mp h7⟩
          obtain ⟨K, hK, hK'⟩ := ((h2 (S, Y) ⟨hS, h5⟩).and (eventually_ge_atTop N)).exists
          rw [← hblock S hS Y K hK', hK]
        · refine Finset.sum_eq_zero fun r _ => ?_
          by_contra hne
          exact hYC (hbound y h3 _ hne).2
    calc shiftIntegral E U y = ∫ v, F v ∂(volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          rfl
      _ = ∫ S, ∫ Y, F (S, Y) := integral_prod _ hFi
      _ = ∫ S in 0..L, ∑ r ∈ translateBlock N, ∫ Y, F (S + (r : ℝ) * L, Y) :=
          integral_eq_integral_block hg hL hgs
      _ = ∫ S in 0..L, ∫ Y in 0..w, (Θ y.2 : ℂ) *
            (stripWeight X G E p L (shiftTuple E y.1 (S, Y)) : ℂ) := by
          refine intervalIntegral.integral_congr fun S hS => ?_
          rw [uIcc_of_le hL.le] at hS
          rw [← integral_finsetSum _ fun r _ => hslice _]
          simp only [hval S hS]
          rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hw]
      _ = _ := by
          simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
          rw [h.integral_stripWeight hL X y.1 h4]
  -- the reflection of the transverse coordinate
  have hmove (y : MarkedPoint m) (v : ℝ × ℝ) : M 1 (shift y v) = shift (M 1 y) (v.1, -v.2) := by
    refine Prod.ext (funext fun j => ?_) rfl
    have h1 : ⟪y.1 j + bandShift E v - p, E 1⟫ = ⟪y.1 j - p, E 1⟫ + v.2 := (inner_shift _ _).2
    simp only [M, shift, shiftTuple, bandMirror, bandShift] at h1 ⊢
    rw [h1]
    module
  have hdrift (y : MarkedPoint m) :
      stripDrift X G E p (M 1 y).1 = -stripDrift X G E p y.1 := by
    simp only [stripDrift, M, closedMotions_mirror hm1, inner_bandMirror]
    simp only [Fin.isValue, one_ne_zero, if_false, if_true, mul_neg, Finset.sum_neg_distrib]
  have hUi (y : MarkedPoint m) : Integrable fun v : ℝ × ℝ => U (shift y v) := by
    refine (hU.1.continuous.comp (hsc.comp
      (Continuous.prodMk_right y))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ)
      (B + ‖bandCoord E p (y.1 0)‖)) fun v hv => ?_
    by_contra hne
    refine hv (mem_closedBall_zero_iff.mpr ?_)
    have h1 := hB _ (subset_tsupport _ hne)
    change ‖bandCoord E p (y.1 0 + bandShift E v)‖ ≤ B at h1
    rw [bandCoord_add] at h1
    calc ‖v‖ = ‖(bandCoord E p (y.1 0) + v) - bandCoord E p (y.1 0)‖ := by
          rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hneg (f : ℝ × ℝ → ℂ) : ∫ v : ℝ × ℝ, f (v.1, -v.2) = ∫ v, f v := by
    have h1 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    rw [Measure.volume_eq_prod]
    exact h1.integral_comp (MeasurableEquiv.measurableEmbedding _) f
  have havg (y : MarkedPoint m) : bandAverage E p W y =
      (1 / 2 : ℂ) * (shiftIntegral E U y + shiftIntegral E U (M 1 y)) := by
    have h1 : bandAverage E p W y =
        ∫ v : ℝ × ℝ, (1 / 2 : ℂ) * (U (shift y v) + U (shift (M 1 y) (v.1, -v.2))) := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      beta_reduce
      rw [← hmove]
      rfl
    have h2 : Integrable fun v : ℝ × ℝ => U (shift (M 1 y) (v.1, -v.2)) := by
      have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
      have h4 := hUi (M 1 y)
      rw [Measure.volume_eq_prod] at h4 ⊢
      exact (h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h4
    rw [h1, integral_const_mul, integral_add (hUi y) h2,
      hneg fun v => U (shift (M 1 y) v)]
    rfl
  have hM1 : Tendsto (M 1) (𝓝 z) (𝓝 z) := by
    have := (hMc 1).tendsto z
    rwa [hMz] at this
  filter_upwards [hint, hM1.eventually hint] with y h1 h2
  rw [havg, h1, h2, hdrift]
  change _ * (_ + (Θ y.2 : ℂ) * _) = _
  push_cast
  ring

end HearingTetrahedra.Wave.RowEvaluation
