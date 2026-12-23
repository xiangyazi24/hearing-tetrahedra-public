import HearingTetrahedra.ContactRate.Schedule
import Mathlib.Data.Fin.Tuple.Sort

/-! # Exhaustive finite-grid case distinction to chronological gap charts -/
noncomputable section
open scoped BigOperators
namespace HearingTetrahedra.ContactRate
open GridGaussian

/-- One disjoint stable-sort class of labelled mesh schedules. -/
def stableClass (N : ℕ) (π : Equiv.Perm (Fin 4)) : Finset (Fin 4 → Fin N) :=
  Finset.univ.filter fun t => Tuple.sort t = π

/-- The stable chart is in nondecreasing time order, including ties. -/
theorem stableClass_mono {N : ℕ} {π : Equiv.Perm (Fin 4)} {t : Fin 4 → Fin N}
    (ht : t ∈ stableClass N π) : Monotone (t ∘ π) := by
  have he := (Finset.mem_filter.mp ht).2
  simpa only [← he] using Tuple.monotone_sort t

/-- The wrapping gap is zero's interval; the other three are successive
absolute differences. This is total on all tuples and only time-mass on sorted ones. -/
def chronoGap {N : ℕ} (s : Fin 4 → Fin N) (j : Fin 4) : ℕ :=
  ![N-((s 3).val-(s 0).val),(s 1).val-(s 0).val,
    (s 2).val-(s 1).val,(s 3).val-(s 2).val] j

theorem chronoGap_bound {N : ℕ} (s : Fin 4 → Fin N) (j : Fin 4) : chronoGap s j ≤ N := by
  have h0 := (s 0).isLt; have h1 := (s 1).isLt
  have h2 := (s 2).isLt; have h3 := (s 3).isLt
  fin_cases j <;> simp [chronoGap] <;> omega

theorem chronoGap_total {N : ℕ} {s : Fin 4 → Fin N} (hs : Monotone s) :
    (∑ j, chronoGap s j) = N := by
  have h1 : (s 0).val ≤ (s 1).val := hs (by decide : (0:Fin 4) ≤ 1)
  have h2 : (s 1).val ≤ (s 2).val := hs (by decide : (1:Fin 4) ≤ 2)
  have h3 : (s 2).val ≤ (s 3).val := hs (by decide : (2:Fin 4) ≤ 3)
  have hN := (s 3).isLt
  simp [Fin.sum_univ_succ,chronoGap]
  omega

/-- The bounded integer gap index, with a permitted relabelling of vertices. -/
def scheduleCode {N : ℕ} (π slot : Equiv.Perm (Fin 4)) (t : Fin 4 → Fin N) :
    Fin N × (Fin 4 → Fin (N+1)) :=
  (t (π 0),fun j => ⟨chronoGap (t ∘ π) (slot j), Nat.lt_succ_of_le (chronoGap_bound _ _)⟩)

/-- The bounded simplex of gaps in `row_gap_origin_upper`. -/
def gapSimplex (N : ℕ) : Finset (Fin 4 → Fin (N+1)) :=
  Finset.univ.filter fun g => (∑ i,(g i).val) = N

theorem code_in_simplex {N : ℕ} (π slot : Equiv.Perm (Fin 4)) {t : Fin 4 → Fin N}
    (ht : t ∈ stableClass N π) : (scheduleCode π slot t).2 ∈ gapSimplex N := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change (∑ j, chronoGap (t ∘ π) (slot j)) = N
  rw [Equiv.sum_comp slot (chronoGap (t ∘ π))]
  exact chronoGap_total (stableClass_mono ht)

/-- The first jump and the three direct gaps reconstruct the labelled schedule.
Injectivity holds with weak inequalities, so repeated times cause no gap. -/
theorem scheduleCode_injOn {N : ℕ} (π slot : Equiv.Perm (Fin 4)) :
    Set.InjOn (scheduleCode (N:=N) π slot) (stableClass N π) := by
  intro t ht u hu he
  have mt := stableClass_mono ht
  have mu := stableClass_mono hu
  let a := t ∘ π
  let b := u ∘ π
  have eq0 : (a 0).val = (b 0).val := congrArg (fun p : Fin N × (Fin 4 → Fin (N+1)) => p.1.val) he
  have hg (j : Fin 4) : chronoGap a j = chronoGap b j := by
    have h := congrArg (fun p : Fin N × (Fin 4 → Fin (N+1)) => (p.2 (slot.symm j)).val) he
    simpa only [scheduleCode,a,b,Equiv.apply_symm_apply] using h
  have g1 := hg 1; have g2 := hg 2; have g3 := hg 3
  change (a 1).val-(a 0).val = (b 1).val-(b 0).val at g1
  change (a 2).val-(a 1).val = (b 2).val-(b 1).val at g2
  change (a 3).val-(a 2).val = (b 3).val-(b 2).val at g3
  have a01 : (a 0).val ≤ (a 1).val := mt (by decide : (0:Fin 4) ≤ 1)
  have a12 : (a 1).val ≤ (a 2).val := mt (by decide : (1:Fin 4) ≤ 2)
  have a23 : (a 2).val ≤ (a 3).val := mt (by decide : (2:Fin 4) ≤ 3)
  have b01 : (b 0).val ≤ (b 1).val := mu (by decide : (0:Fin 4) ≤ 1)
  have b12 : (b 1).val ≤ (b 2).val := mu (by decide : (1:Fin 4) ≤ 2)
  have b23 : (b 2).val ≤ (b 3).val := mu (by decide : (2:Fin 4) ≤ 3)
  have e1 : (a 1).val = (b 1).val := by omega
  have e2 : (a 2).val = (b 2).val := by omega
  have e3 : (a 3).val = (b 3).val := by omega
  have ab : a = b := funext fun
    | 0 => Fin.ext eq0
    | 1 => Fin.ext e1
    | 2 => Fin.ext e2
    | 3 => Fin.ext e3
  funext j
  simpa [a,b,Function.comp_apply] using congrFun ab (π.symm j)

/-- One order costs at most all origins times one simplex sum. -/
theorem stableClass_sum_le {N : ℕ} (π slot : Equiv.Perm (Fin 4))
    (F : (Fin 4 → Fin (N+1)) → ℝ) (hF : ∀ g, 0 ≤ F g) :
    (∑ t ∈ stableClass N π, F (scheduleCode π slot t).2) ≤
      ∑ _o : Fin N, ∑ g ∈ gapSimplex N, F g := by
  classical
  let S := stableClass N π
  let C := scheduleCode (N:=N) π slot
  let T : Finset (Fin N × (Fin 4 → Fin (N+1))) := Finset.univ.product (gapSimplex N)
  have sub : S.image C ⊆ T := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,code_in_simplex π slot ht⟩
  calc
    (∑ t ∈ S, F (C t).2) = ∑ z ∈ S.image C, F z.2 :=
      (Finset.sum_image (f:=fun z => F z.2) (scheduleCode_injOn π slot)).symm
    _ ≤ ∑ z ∈ T, F z.2 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hF z.2)
    _ = _ := Finset.sum_product _ _ (fun z => F z.2)

/-- All schedules contribute once to their stable order, before any optional
overgrowth to the full gap simplex. There are precisely 24 summands. -/
theorem allSchedules_sum {N : ℕ} (f : (Fin 4 → Fin N) → ℝ) :
    (∑ t, f t) = ∑ π : Equiv.Perm (Fin 4), ∑ t ∈ stableClass N π, f t := by
  classical
  exact (Finset.sum_fiberwise Finset.univ (fun t : Fin 4 → Fin N => Tuple.sort t) f).symm

theorem number_of_orders : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm,Fintype.card_fin]; decide

open TetraGram in
/-- The full anchor sum is at most 24 canonical row sums with their
bounded gaps. `physical` records only the finite signed-isometry
identification of each individual sorted step path with a cumulative row. -/
theorem anchorSum_le_physicalRows (v : Face → Point) (w : Fin 4 → Fin 3 → ℝ)
    (N : ℕ) (row : Equiv.Perm (Fin 4) → Fin 3)
    (slot : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4))
    (physical : ∀ π, ∀ t ∈ stableClass N π, energy (gridCoeff w t) =
      gapExponent (normalizedPoints v (row π))
        (fun j => (((scheduleCode π (slot π) t).2 j).val:ℝ)) (N:ℝ)) :
    (∑ t, Real.exp (energy (gridCoeff (N:=N) w t))) ≤
      ∑ π : Equiv.Perm (Fin 4), ∑ _u : Fin N, ∑ g ∈ gapSimplex N,
        Real.exp (gapExponent (normalizedPoints v (row π)) (fun i => ((g i).val:ℝ)) (N:ℝ)) := by
  classical
  rw [allSchedules_sum (fun t : Fin 4 → Fin N => Real.exp (energy (gridCoeff w t)))]
  apply Finset.sum_le_sum
  intro π _
  let F (g : Fin 4 → Fin (N+1)) :=
    Real.exp (gapExponent (normalizedPoints v (row π)) (fun i => ((g i).val:ℝ)) (N:ℝ))
  calc
    _ = ∑ t ∈ stableClass N π, F (scheduleCode π (slot π) t).2 :=
      Finset.sum_congr rfl (fun t ht => congrArg Real.exp (physical π t ht))
    _ ≤ _ := stableClass_sum_le π (slot π) F (fun g => (Real.exp_pos _).le)

end HearingTetrahedra.ContactRate
