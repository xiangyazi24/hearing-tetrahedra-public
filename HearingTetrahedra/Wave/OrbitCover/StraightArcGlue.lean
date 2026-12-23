import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Gluing local coordinates along an interval

The parameter of a band is an interval, so there is no monodromy. Local functions on a compact
interval which differ by locally constant functions on their overlaps are all translates of one
function.
-/

open Set Filter Metric
open scoped Topology

namespace HearingTetrahedra.Wave.OrbitCover

/-- The part of the unit interval within `r` of `p`. -/
def arcPiece (p r : ℝ) : Set ℝ := Icc (p - r) (p + r) ∩ Icc 0 1

/-- **No monodromy on an interval.** -/
theorem exists_glued_coordinate {E : Type*} [AddCommGroup E] {r : ℝ → ℝ} {f : ℝ → ℝ → E}
    (hr : ∀ p ∈ Icc (0 : ℝ) 1, 0 < r p)
    (rigid : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ arcPiece p (r p) ∩ arcPiece p' (r p'),
        ∀ᶠ q' in 𝓝[arcPiece p (r p) ∩ arcPiece p' (r p')] q,
          f p q' - f p' q' = f p q - f p' q) :
    ∃ F : ℝ → E, ∀ q ∈ Icc (0 : ℝ) 1, ∃ p ∈ Icc (0 : ℝ) 1, ∃ c : E,
      ∀ᶠ q' in 𝓝[Icc 0 1] q, q' ∈ arcPiece p (r p) ∧ F q' = f p q' + c := by
  have overlap : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ arcPiece p (r p) ∩ arcPiece p' (r p'),
      ∀ b ∈ arcPiece p (r p) ∩ arcPiece p' (r p'), f p a - f p' a = f p b - f p' b := by
    intro p hp p' hp' a ha b hb
    set S := arcPiece p (r p) ∩ arcPiece p' (r p')
    have conv : Convex ℝ S := ((convex_Icc _ _).inter (convex_Icc _ _)).inter
      ((convex_Icc _ _).inter (convex_Icc _ _))
    have : PreconnectedSpace S := Subtype.preconnectedSpace conv.isPreconnected
    have locconst : IsLocallyConstant fun q : S => f p q - f p' q := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun q => ?_
      have h := rigid p hp p' hp' q q.2
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [continuous_subtype_val.continuousAt.eventually h] with q' hq'
      exact hq' q'.2
    exact locconst.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  have cover : Icc (0 : ℝ) 1 ⊆ ⋃ p : Icc (0 : ℝ) 1, ball (p : ℝ) (r p) := fun q hq =>
    mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr q hq)⟩
  obtain ⟨δ, hδ, lebesgue⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => isOpen_ball) cover
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hN : (0 : ℝ) < m + 1 := by positivity
  set N : ℝ := m + 1 with hNdef
  set h : ℝ := 1 / N with hhdef
  have hh : 0 < h := one_div_pos.mpr hN
  have hhN : h * N = 1 := by rw [hhdef]; field_simp
  have small : 2 * h < δ := by
    have h1 : 2 / δ < N := hm.trans (by rw [hNdef]; linarith)
    rw [div_lt_iff₀ hδ] at h1
    rw [hhdef, mul_one_div, div_lt_iff₀ hN]
    linarith
  have knot (j : ℕ) (hj : j ≤ m) : (j : ℝ) * h ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have h1 : (j : ℝ) ≤ N := by
      rw [hNdef]
      exact_mod_cast Nat.le_succ_of_le hj
    exact (mul_le_mul_of_nonneg_right h1 hh.le).trans_eq (by rw [mul_comm, hhN])
  have pick : ∀ j : ℕ, ∃ p : Icc (0 : ℝ) 1, j ≤ m →
      ∀ q ∈ Icc (0 : ℝ) 1, dist q (j * h) < δ → q ∈ arcPiece p (r p) := by
    intro j
    by_cases hj : j ≤ m
    · obtain ⟨p, hp⟩ := lebesgue _ (knot j hj)
      refine ⟨p, fun _ q hq hd => ⟨?_, hq⟩⟩
      have h1 := hp (mem_ball.mpr hd)
      rw [mem_ball, Real.dist_eq, abs_lt] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact ⟨⟨0, le_rfl, zero_le_one⟩, fun h' => absurd h' hj⟩
  choose P hP using pick
  let c : ℕ → E := Nat.rec 0 fun j cj =>
    cj + f (P j) (((j + 1 : ℕ) : ℝ) * h) - f (P (j + 1)) (((j + 1 : ℕ) : ℝ) * h)
  let G : ℕ → ℝ → E := fun j q => f (P j) q + c j
  have adjacent (j : ℕ) (hj : j + 1 ≤ m) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
      (h0 : dist q (j * h) < δ) (h1 : dist q (((j + 1 : ℕ) : ℝ) * h) < δ) :
      G j q = G (j + 1) q := by
    have hj' : j ≤ m := (Nat.le_succ j).trans hj
    have hk := knot (j + 1) hj
    have d0 : dist (((j + 1 : ℕ) : ℝ) * h) (j * h) < δ := by
      rw [Real.dist_eq, Nat.cast_add_one, add_one_mul, add_sub_cancel_left, abs_of_pos hh]
      linarith
    have d1 : dist (((j + 1 : ℕ) : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) < δ := by
      rw [dist_self]
      exact hδ
    have key := overlap (P j) (P j).2 (P (j + 1)) (P (j + 1)).2 q
      ⟨hP j hj' q hq h0, hP (j + 1) hj q hq h1⟩ _
      ⟨hP j hj' _ hk d0, hP (j + 1) hj _ hk d1⟩
    change f (P j) q + c j = f (P (j + 1)) q
      + (c j + f (P j) (((j + 1 : ℕ) : ℝ) * h) - f (P (j + 1)) (((j + 1 : ℕ) : ℝ) * h))
    rw [sub_eq_sub_iff_add_eq_add] at key
    rw [← sub_eq_zero]
    have e : f (P j) q + c j - (f (P (j + 1)) q
        + (c j + f (P j) (((j + 1 : ℕ) : ℝ) * h) - f (P (j + 1)) (((j + 1 : ℕ) : ℝ) * h)))
        = (f (P j) q + f (P (j + 1)) (((j + 1 : ℕ) : ℝ) * h))
          - (f (P j) (((j + 1 : ℕ) : ℝ) * h) + f (P (j + 1)) q) := by abel
    rw [e, key, sub_self]
  let k : ℝ → ℕ := fun q => min ⌊q * N⌋₊ m
  have near (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : (k q : ℝ) * h ≤ q ∧ q ≤ (k q : ℝ) * h + h := by
    have h0 : 0 ≤ q * N := mul_nonneg hq.1 hN.le
    have back : q * N * h = q := by rw [mul_assoc, mul_comm N, hhN, mul_one]
    have low : (k q : ℝ) ≤ q * N :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h0)
    have up : q * N ≤ (k q : ℝ) + 1 := by
      rcases le_total ⌊q * N⌋₊ m with hc | hc
      · simp only [k, min_eq_left hc]
        exact (Nat.lt_floor_add_one _).le
      · simp only [k, min_eq_right hc]
        exact (mul_le_mul_of_nonneg_right hq.2 hN.le).trans_eq (by rw [one_mul, hNdef])
    constructor
    · exact (mul_le_mul_of_nonneg_right low hh.le).trans_eq back
    · have h1 := mul_le_mul_of_nonneg_right up hh.le
      rwa [back, add_one_mul] at h1
  refine ⟨fun q => G (k q) q, fun q hq => ⟨P (k q), (P (k q)).2, c (k q), ?_⟩⟩
  have hk : k q ≤ m := min_le_right _ _
  have close : ∀ᶠ q' in 𝓝[Icc 0 1] q, dist q' q < h / 2 :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q (half_pos hh))
  filter_upwards [close, self_mem_nhdsWithin] with q' hd hq'
  have hk' : k q' ≤ m := min_le_right _ _
  have n1 := near q hq
  have n2 := near q' hq'
  rw [Real.dist_eq, abs_lt] at hd
  have d0 : dist q' ((k q : ℝ) * h) < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [n1.1, n1.2, hd.1, hd.2]
  have d1 : dist q' ((k q' : ℝ) * h) < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [n2.1, n2.2]
  refine ⟨hP _ hk q' hq' d0, ?_⟩
  change G (k q') q' = G (k q) q'
  have step : k q' ≤ k q + 1 ∧ k q ≤ k q' + 1 := by
    have bound : ∀ a b : ℕ, (a : ℝ) * h < (b : ℝ) * h + 2 * h → a ≤ b + 1 := by
      intro a b hab
      rw [← add_mul] at hab
      have h1 := lt_of_mul_lt_mul_right hab hh.le
      have h2 : a < b + 2 := by exact_mod_cast h1
      omega
    exact ⟨bound _ _ (by linarith [n1.1, n1.2, n2.1, n2.2, hd.1, hd.2]),
      bound _ _ (by linarith [n1.1, n1.2, n2.1, n2.2, hd.1, hd.2])⟩
  rcases lt_trichotomy (k q') (k q) with hlt | heq | hlt
  · have e : k q = k q' + 1 := by omega
    rw [e] at d0 hk ⊢
    exact adjacent _ hk q' hq' d1 d0
  · rw [heq]
  · have e : k q' = k q + 1 := by omega
    rw [e] at d1 hk' ⊢
    exact (adjacent _ hk' q' hq' d0 d1).symm

end HearingTetrahedra.Wave.OrbitCover
