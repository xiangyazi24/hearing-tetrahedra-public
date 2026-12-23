import HearingTetrahedra.ContactTypes.IntrinsicSupport

/-!
# Transport of individual support coordinates

The index maps go from a NEW vertex to its old vertex. There is no positivity hypothesis at a
zero coordinate.

Index maps and weight transport.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- The concrete chart associated to an ordered list of face labels. -/
def supportChart (u : Face → Point) (σ : Equiv.Perm Face) : Face → Point :=
  ![0, u (σ 0), u (σ 0) + u (σ 1), -u (σ 2)]

/-- The mean transforms affinely for a unit-mass row, including zero weights. -/
theorem mean_reindex {p q : Face → Point} (h : Row p) (τ : Equiv.Perm Face)
    (e : ℝ) (t : Point) (hq : ∀ j, q j = e • p (τ j) + t) :
    mean q (h.weight ∘ τ) = e • mean p h.weight + t := by
  calc
    _ = ∑ j, h.weight (τ j) • (e • p (τ j) + t) := by
      simp only [mean, Function.comp_apply, hq]
    _ = ∑ j, h.weight j • (e • p j + t) :=
      Equiv.sum_comp τ (fun j => h.weight j • (e • p j + t))
    _ = (∑ j, e • (h.weight j • p j)) + ∑ j, h.weight j • t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [smul_add, smul_comm (h.weight j) e])
    _ = _ := by rw [← Finset.smul_sum, ← Finset.sum_smul, h.simplex.2, one_smul, mean]

/-- Equality of every vertex distance, including the distances at zero weights. -/
theorem norm_reindex {p q : Face → Point} (h : Row p) (τ : Equiv.Perm Face)
    {e : ℝ} (t : Point) (he : |e| = 1) (hq : ∀ j, q j = e • p (τ j) + t) (i : Face) :
    ‖q i - mean q (h.weight ∘ τ)‖ = ‖p (τ i) - mean p h.weight‖ := by
  rw [mean_reindex h τ e t hq, hq, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs, he, one_mul]

/-- Transport with reindexed weights and the same attained radius. -/
def Row.reindex {p q : Face → Point} (h : Row p) (τ : Equiv.Perm Face)
    {e : ℝ} (t : Point) (he : |e| = 1) (hq : ∀ j, q j = e • p (τ j) + t) : Row q where
  weight := h.weight ∘ τ
  simplex := ⟨fun i => h.simplex.1 (τ i), (Equiv.sum_comp τ h.weight).trans h.simplex.2⟩
  radius := h.radius
  encloses i := (norm_reindex h τ t he hq i).trans_le (h.encloses (τ i))
  touches i hi := (norm_reindex h τ t he hq i).trans (h.touches (τ i) hi)

/-- The labels of the steps in each order. -/
def cycleFaces : Fin 3 → Equiv.Perm Face :=
  ![Equiv.swap 2 3, Equiv.refl Face, Equiv.swap 1 2]

/-- The four edge differences recover all four physical steps, cyclically. -/
theorem cycle_increment (u : Face → Point) (hb : u 0 + u 1 + u 2 + u 3 = 0)
    (k : Fin 3) (i : Face) :
    CumulativeOrders.cumulativeOrdersOfSteps u k (i+1) - CumulativeOrders.cumulativeOrdersOfSteps u k i = u (cycleFaces k i) := by
  have hl : u 3 = -(u 0 + u 1 + u 2) := eq_neg_of_add_eq_zero_right hb
  fin_cases k <;> fin_cases i <;>
    simp [CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders, cycleFaces, Equiv.swap_apply_def,
      Matrix.cons_val, hl] ; abel

/-- Rotation of vertex indices, written new-to-old. -/
def cyclicStart (r : Face) : Equiv.Perm Face where
  toFun j := r+j
  invFun j := j-r
  left_inv j := by dsimp; abel
  right_inv j := by dsimp; abel

/-- For the displayed chart the fourth *step* determines its third *face argument*. -/
def chartFaces (ord : Equiv.Perm Face) (r : Face) : Equiv.Perm Face :=
  ((Equiv.swap 2 3).trans (cyclicStart r)).trans ord

/-- Coordinates of a cyclic rotation. Its fourth vertex is minus the *last* step,
not minus the step preceding that vertex. -/
theorem chart_at_start (p u : Face → Point) (ord : Equiv.Perm Face)
    (hi : ∀ j, p (j+1)-p j = u (ord j)) (r : Face) (j : Face) :
    supportChart u (chartFaces ord r) j = p (cyclicStart r j) - p r := by
  have h1 := hi r
  have h2 := hi (r+1)
  have h4 := hi (r+3)
  have h12 : (1+1 : Face) = 2 := by decide
  have h30 : (3+1 : Face) = 0 := by decide
  rw [add_assoc, h12] at h2
  rw [add_assoc, h30, add_zero] at h4
  fin_cases j <;> simp [supportChart, chartFaces, cyclicStart, Equiv.swap_apply_def, Matrix.cons_val]
  all_goals first | exact h1.symm | rw [← h1, ← h2]; abel | rw [← h4]; abel

/-- The row at any cyclic cut, with all its four weights transported. -/
def rowAtStart (p u : Face → Point) (ord : Equiv.Perm Face)
    (hi : ∀ j, p (j+1)-p j = u (ord j)) (r : Face) (h : Row p) :
    Row (supportChart u (chartFaces ord r)) :=
  h.reindex (cyclicStart r) (-p r) (by norm_num : |(1:ℝ)|=1)
    (fun j => by simpa only [one_smul, sub_eq_add_neg] using chart_at_start p u ord hi r j)

/-- If the omitted old vertex is r+3, the displayed triangle, not a radius-only
surrogate, has the remaining three positive coordinates and the original radius. -/
theorem three_at_start (p u : Face → Point) (ord : Equiv.Perm Face)
    (hi : ∀ j, p (j+1)-p j = u (ord j)) (r : Face) (h : Row p)
    (hz : h.weight (r+3) = 0)
    (hp : ∀ j : Fin 3, 0 < h.weight (r+j.castSucc)) :
    let σ := chartFaces ord r
    let O := mean (supportChart u σ) (rowAtStart p u ord hi r h).weight
    CumulativeOrders.PositiveBall (![0, u (σ 0), u (σ 0)+u (σ 1)] : Fin 3 → Point) O h.radius := by
  let σ := chartFaces ord r
  let b := rowAtStart p u ord hi r h
  change CumulativeOrders.PositiveBall _ (mean (supportChart u σ) b.weight) h.radius
  have z : b.weight 3 = 0 := hz
  have pos (j : Fin 3) : 0 < b.weight j.castSucc := hp j
  have he (j : Fin 3) : (supportChart u σ) j.castSucc =
      (![0, u (σ 0), u (σ 0)+u (σ 1)] : Fin 3 → Point) j := by fin_cases j <;> rfl
  refine ⟨fun i => (he i) ▸ b.touches i.castSucc (pos i), fun j => b.weight j.castSucc,
    pos, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    change b.weight 0 + b.weight 1 + b.weight 2 = 1
    have hmass := b.simplex.2
    simpa only [Fin.sum_univ_four, Fin.sum_univ_three, z, add_zero] using hmass
  · unfold mean
    rw [Fin.sum_univ_four, Fin.sum_univ_three, z, zero_smul, add_zero]
    rfl

/-- A two-point optimum of a nondegenerate segment has the midpoint weight and radius. -/
theorem segment_weights {D O : Point} {r t : ℝ} (hD : D ≠ 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : O = t • D)
    (h0 : ‖(0:Point)-O‖ = r) (h1 : ‖D-O‖ = r) :
    t=1/2 ∧ O=(1/2:ℝ) • D ∧ r=‖D‖/2 := by
  subst O
  rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h0
  have he : D-t • D = (1-t) • D := by module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')] at h1
  have hdiff : (2*t-1)*‖D‖=0 := by nlinarith only [h0,h1]
  have hhalf := (mul_eq_zero.mp hdiff).resolve_right (norm_ne_zero_iff.mpr hD)
  have hh : t=1/2 := by linarith
  exact ⟨hh,by rw [hh],by rw [hh] at h0; linarith⟩

end HearingTetrahedra.ContactTypes
