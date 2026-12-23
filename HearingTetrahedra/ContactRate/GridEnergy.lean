import HearingTetrahedra.ContactRate.GridGaussian
import HearingTetrahedra.ContactRate.ContactGeometry
import Mathlib.Order.Interval.Finset.Fin

/-! # The Gaussian score of an ordered schedule

A mark at time `t` samples precisely the slots strictly preceding `t`.
Consequently the uncentered coefficient is a tail, not a prefix. Its
difference from the negative cumulative point is constant in time, and
disappears under centering. Coincident marks and the wrap gap are included.
-/

noncomputable section

namespace HearingTetrahedra.ContactRate.GridEnergy

open TetraGram CumulativeOrders ContactTypes WithLp MeasureTheory
open scoped BigOperators

variable {N : ℕ}

/-- The active cumulative vertex on an integer slot, with both pieces
of the circular wrap interval labeled zero. -/
def slot (t : Fin 4 → Fin N) (s : Fin N) : Fin 4 :=
  if s < t 0 then 0 else if s < t 1 then 1 else
  if s < t 2 then 2 else if s < t 3 then 3 else 0

/-- The occupation count of a row vertex, in grid time units. -/
def duration (t : Fin 4 → Fin N) (i : Fin 4) : ℝ :=
  ((Finset.univ.filter fun s => slot t s = i).card : ℝ)

private theorem grouped (t : Fin 4 → Fin N) (f : Fin 4 → ℝ) :
    ∑ s : Fin N, f (slot t s) = ∑ i, duration t i * f i := by
  classical
  calc
    _ = ∑ s : Fin N, ∑ i : Fin 4, if slot t s = i then f i else 0 := by simp
    _ = ∑ i : Fin 4, ∑ s : Fin N, if slot t s = i then f i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [duration, nsmul_eq_mul]

/-- Zero-duration contacts are allowed and all durations add to N. -/
theorem duration_total (t : Fin 4 → Fin N) : ∑ i, duration t i = N := by
  simpa using (grouped t (fun _ => 1)).symm

/-- The integer counts equal the three forward differences and the wrap
difference, including every boundary case with coincident times. -/
theorem duration_values (t : Fin 4 → Fin N) (ht : Monotone t) :
    duration t = ![(N : ℝ) + (t 0 : ℕ) - (t 3 : ℕ),
      ((t 1 : ℕ) : ℝ) - (t 0 : ℕ), ((t 2 : ℕ) : ℝ) - (t 1 : ℕ),
      ((t 3 : ℕ) : ℝ) - (t 2 : ℕ)] := by
  classical
  have h01 := ht (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := ht (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := ht (show (2 : Fin 4) ≤ 3 by decide)
  have set1 : (Finset.univ.filter fun s => slot t s = 1) = Finset.Ico (t 0) (t 1) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Finset.mem_univ, true_and, slot]
    split_ifs <;> omega
  have set2 : (Finset.univ.filter fun s => slot t s = 2) = Finset.Ico (t 1) (t 2) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Finset.mem_univ, true_and, slot]
    split_ifs <;> omega
  have set3 : (Finset.univ.filter fun s => slot t s = 3) = Finset.Ico (t 2) (t 3) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Finset.mem_univ, true_and, slot]
    split_ifs <;> omega
  have h1 : duration t 1 = ((t 1 : ℕ) : ℝ) - (t 0 : ℕ) := by
    rw [duration, set1, Fin.card_Ico, Nat.cast_sub (show (t 0).val ≤ (t 1).val from h01)]
  have h2 : duration t 2 = ((t 2 : ℕ) : ℝ) - (t 1 : ℕ) := by
    rw [duration, set2, Fin.card_Ico, Nat.cast_sub (show (t 1).val ≤ (t 2).val from h12)]
  have h3 : duration t 3 = ((t 3 : ℕ) : ℝ) - (t 2 : ℕ) := by
    rw [duration, set3, Fin.card_Ico, Nat.cast_sub (show (t 2).val ≤ (t 3).val from h23)]
  have hs := duration_total t
  rw [Fin.sum_univ_four, h1, h2, h3] at hs
  funext i
  fin_cases i
  · change duration t 0 = (N : ℝ) + (t 0 : ℕ) - (t 3 : ℕ)
    linarith
  · exact h1
  · exact h2
  · exact h3

/-- The four successive coordinate differences of a closed row. -/
def weights (p : Fin 4 → Point) (i : Fin 4) (r : Fin 3) : ℝ :=
  (![p 1 r - p 0 r, p 2 r - p 1 r, p 3 r - p 2 r, p 0 r - p 3 r] : Fin 4 → ℝ) i

/-- The tail coefficient on a particular slot; the sign is forced by the
strict prefix in the sampled position. -/
theorem step_eq (p : Fin 4 → Point) (t : Fin 4 → Fin N) (ht : Monotone t)
    (s : Fin N) (r : Fin 3) :
    GridGaussian.step (weights p) (fun i => (t i).val) (s,r) =
      p 0 r - p (slot t s) r := by
  have h01 := ht (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := ht (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := ht (show (2 : Fin 4) ≤ 3 by decide)
  simp only [GridGaussian.step, Fin.sum_univ_four, weights, Matrix.cons_val]
  simp only [show ∀ i : Fin 4, s.val < (t i).val ↔ s < t i from fun _ => Iff.rfl]
  unfold slot
  split_ifs <;> first | omega | ring

private theorem scalar_variance (hN : 0 < N) (c : ℝ) (b : Fin N → ℝ) :
    (∑ s : Fin N, ((c - b s) - (∑ i : Fin N, (c - b i))/(N : ℝ))^2) =
      (∑ s : Fin N, (b s)^2) - (∑ s : Fin N, b s)^2/(N : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let m := (∑ i : Fin N, b i)/(N : ℝ)
  have hm : (N : ℝ) * m = ∑ i : Fin N, b i := by
    dsimp [m]
    field_simp [hn]
  have shift (s : Fin N) :
      (c - b s) - (∑ i : Fin N, (c - b i))/(N : ℝ) = m - b s := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, m]
    field_simp [hn]
    ring
  simp_rw [shift, show ∀ s : Fin N, (m - b s)^2 = m^2 - (2*m)*b s + (b s)^2
    from fun s => by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← hm]
  field_simp [hn]
  ring

private theorem mean_coord (p : Fin 4 → Point) (g : Fin 4 → ℝ) (r : Fin 3) :
    (ContactTypes.mean p g) r = ∑ i, g i * p i r := by
  simp [ContactTypes.mean, Fin.sum_univ_four, smul_eq_mul]

/-- The concrete centered time coefficients have exactly the exponent of the
geometric row with its gap durations. -/
theorem energy_eq (hN : 0 < N) (p : Fin 4 → Point) (t : Fin 4 → Fin N) (ht : Monotone t) :
    GridGaussian.energy (GridGaussian.center
      (GridGaussian.step (weights p) (fun i => (t i).val) : Fin N × Fin 3 → ℝ)) =
      gapExponent p (duration t) N := by
  let a : Fin N × Fin 3 → ℝ := GridGaussian.step (weights p) (fun i => (t i).val)
  have hc (r : Fin 3) :
      (∑ s : Fin N, (GridGaussian.center a (s,r))^2) =
        (∑ i, duration t i * (p i r)^2) -
          (ContactTypes.mean p (duration t) r)^2/(N : ℝ) := by
    simp only [GridGaussian.center, GridGaussian.mean, a, step_eq p t ht]
    rw [scalar_variance hN (p 0 r) (fun s => p (slot t s) r),
      grouped t (fun i => (p i r)^2), grouped t (fun i => p i r), mean_coord]
  change GridGaussian.energy (GridGaussian.center a) = _
  rw [GridGaussian.energy, Fintype.sum_prod_type, Finset.sum_comm
    (f := fun s r => (GridGaussian.center a (s,r))^2)]
  simp_rw [hc]
  rw [Finset.sum_sub_distrib, Finset.sum_comm
    (f := fun r i => duration t i * (p i r)^2)]
  simp only [← Finset.mul_sum, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
    gapExponent]

/-- A physical ordered list of outward area vectors, in units of three times
volume. The three unoriented orders differ by a permutation of face labels. -/
def faceAt (k : Fin 3) (i : Fin 4) : Face :=
  (![![0,1,3,2], ![0,1,2,3], ![0,2,1,3]] : Fin 3 → Fin 4 → Face) k i

/-- The score uses the physical area normals once normalized, in the order
of the marked faces. -/
def physicalWeight (v : Face → Point) (k : Fin 3) (i : Fin 4) (r : Fin 3) : ℝ :=
  ((3 * volume v)⁻¹ • steps v (faceAt k i)) r

/-- Normalized face normals are successive differences of the
physical cumulative points, including the closing step. -/
theorem physicalWeight_eq (v : Face → Point) (k : Fin 3) :
    physicalWeight v k = weights (normalizedPoints v k) := by
  have hb : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
    have he := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa [steps, Equiv.refl_apply, toLp_add, toLp_zero] using he
  funext i r
  have hr := congrArg (fun x : Point => x r) hb
  simp only [PiLp.add_apply, PiLp.zero_apply] at hr
  have h3 : steps v 3 r = -steps v 0 r - steps v 1 r - steps v 2 r := by
    linarith only [hr]
  fin_cases k <;> fin_cases i <;>
    simp [physicalWeight, weights, normalizedPoints, points, cumulativeOrdersOfSteps,
      cumulativeOrders, faceAt, Matrix.cons_val, smul_eq_mul, h3] <;> ring

end HearingTetrahedra.ContactRate.GridEnergy
