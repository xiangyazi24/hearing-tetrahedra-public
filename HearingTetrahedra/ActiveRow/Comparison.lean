import HearingTetrahedra.ActiveRow.Weights
import HearingTetrahedra.ActiveRow.GermReading
import HearingTetrahedra.AreaNormals.CyclicCofactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Post-trace finite families. Occurrence indices need not have distinct keys; repeated keys
are counted, not deduplicated. -/

noncomputable section
open scoped BigOperators
namespace HearingTetrahedra.ActiveRow.Comparison
open ActiveRow GermReading TetraGram PairedAreas

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Normalized varying function. V is the unscaled even average. -/
def vary (V : Key → E) (k : Key) : E := (k.Q*k.skew)⁻¹ • V k

/-- Constant contributed by one occurrence before its subtraction. -/
def frozen (r : Row) : ℝ := r.coeff*r.fixed.value

/-- Integer coefficient, keeping all occurrences with their own weights. -/
def mult [DecidableEq Key] (I : Finset ι) (r : ι → Row) (k : Key) : ℕ :=
  ∑ i ∈ I, if (r i).key = k then (r i).owner.weight else 0

/-- Distribution of the common row coefficient over the varying and frozen terms. -/
theorem oneRow (V : Key → E) (oneG : E) (r : Row) :
    r.term V oneG = (r.owner.weight : ℝ) • vary V r.key - frozen r • oneG := by
  rw [Row.term_split]
  simp only [vary, frozen, smul_smul, Row.coeff, Slot.amplitude_eq, div_eq_mul_inv]

/-- Regroup by key but do not discard or equate individual frozen values. -/
theorem grouped [DecidableEq Key] (I : Finset ι) (r : ι → Row)
    (s : Finset Key) (hs : ∀ i ∈ I, (r i).key ∈ s) (V : Key → E) (oneG : E) :
    (∑ i ∈ I, (r i).term V oneG) =
      jet (vary V) oneG s (mult I r) (∑ i ∈ I, frozen (r i)) := by
  classical
  have hr : ∀ i ∈ I, (∑ k ∈ s, ((if (r i).key = k then (r i).owner.weight else 0 : ℕ) : ℝ) •
      vary V k) = ((r i).owner.weight : ℝ) • vary V (r i).key := by
    intro i hi
    calc
      _ = ∑ k ∈ s, if (r i).key = k then ((r i).owner.weight : ℝ) • vary V k else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : (r i).key = k <;> simp [h]
      _ = _ := by simp [hs i hi, eq_comm]
  simp_rw [oneRow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
  unfold jet
  congr 1
  calc
    _ = ∑ i ∈ I, ∑ k ∈ s, ((if (r i).key = k then (r i).owner.weight else 0 : ℕ) : ℝ) •
          vary V k := Finset.sum_congr rfl (fun i hi => (hr i hi).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [mult, Nat.cast_sum, Finset.sum_smul]

/-- A nonempty occurrence list puts strictly positive integer weight on a key. -/
theorem positive_key [DecidableEq Key] (I : Finset ι) (r : ι → Row)
    (hI : I.Nonempty) (s : Finset Key) (hs : ∀ i ∈ I, (r i).key ∈ s) :
    ∃ k ∈ s, 0 < mult I r k := by
  obtain ⟨i, hi⟩ := hI
  refine ⟨(r i).key, hs i hi, ?_⟩
  have hpos : 0 < (r i).owner.weight := by
    cases (r i).owner <;> norm_num [Slot.weight]
  unfold mult
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, by simpa using hpos⟩

/-- Corrected signals agree at the two tested physical times. Only the
finite-additivity and local-evaluation consequences from above are used here.
Equality of all counts is extensional equality of the weighted multisets. -/
theorem compare [DecidableEq Key] (V : Key → E) (oneG : E) (one_ne : oneG ≠ 0)
    (read : HasRead (vary V) oneG)
    (A B : ℝ → E) (LA LB : ℝ)
    (eqA : A LA = B LA) (eqB : A LB = B LB)
    (earlyA : LB < LA → A LB = 0) (earlyB : LA < LB → B LA = 0)
    (I : Finset ι) (J : Finset κ) (r : ι → Row) (p : κ → Row)
    (ih : I.Nonempty) (jh : J.Nonempty)
    (atA : A LA = ∑ i ∈ I, (r i).term V oneG)
    (atB : B LB = ∑ j ∈ J, (p j).term V oneG) :
    LA = LB ∧ (∀ k, mult I r k = mult J p k) ∧
      (∑ i ∈ I, frozen (r i)) = ∑ j ∈ J, frozen (p j) := by
  classical
  let s := I.image (fun i => (r i).key) ∪ J.image (fun j => (p j).key)
  have hsI : ∀ i ∈ I, (r i).key ∈ s :=
    fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hsJ : ∀ j ∈ J, (p j).key ∈ s :=
    fun j hj => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  have ha := atA.trans (grouped I r s hsI V oneG)
  have hb := atB.trans (grouped J p s hsJ V oneG)
  obtain ⟨k, hk, pk⟩ := positive_key I r ih s hsI
  obtain ⟨l, hl, pl⟩ := positive_key J p jh s hsJ
  have na := jet_ne_zero (vary V) oneG read s (mult I r) (∑ i ∈ I, frozen (r i)) hk pk
  have nb := jet_ne_zero (vary V) oneG read s (mult J p) (∑ j ∈ J, frozen (p j)) hl pl
  have ht : LA = LB := by
    rcases lt_trichotomy LA LB with h|h|h
    · exact (na (ha.symm.trans (eqA.trans (earlyB h)))).elim
    · exact h
    · exact (nb (hb.symm.trans (eqB.symm.trans (earlyA h)))).elim
  have hjet := ha.symm.trans (eqA.trans ((congrArg B ht).trans hb))
  have hcnt := recover (vary V) oneG read s (mult I r) (mult J p) _ _ hjet
  have allcnt : ∀ x, mult I r x = mult J p x := by
    intro x
    by_cases hx : x ∈ s
    · exact hcnt x hx
    · have hI : ∀ i ∈ I, (r i).key ≠ x := fun i hi e => hx (e ▸ hsI i hi)
      have hJ : ∀ j ∈ J, (p j).key ≠ x := fun j hj e => hx (e ▸ hsJ j hj)
      calc
        _ = 0 := Finset.sum_eq_zero (fun i hi => if_neg (hI i hi))
        _ = _ := (Finset.sum_eq_zero (fun j hj => if_neg (hJ j hj))).symm
  refine ⟨ht, allcnt, ?_⟩
  unfold jet at hjet
  rw [funext allcnt] at hjet
  have he := sub_right_inj.mp hjet
  have hn := sub_eq_zero.mpr he
  rw [← sub_smul] at hn
  exact sub_eq_zero.mp ((smul_eq_zero.mp hn).resolve_right one_ne)

/-- Sorted roots of the same sum and product, also for repeated roots. -/
theorem ordered_pair {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : a+b=c+d) (hp : a*b=c*d) : a=c ∧ b=d := by
  have h : (a-c)*(a-d)=0 := by nlinarith [congrArg (fun x : ℝ => a*x) hs]
  rcases mul_eq_zero.mp h with h|h
  · constructor <;> linarith
  · constructor <;> linarith

/-- Dimensional face area at a given label in an ordered partition. -/
def areas (v : Face → Point) (ρ : Equiv.Perm Face) (i : Face) : ℝ := faceArea v (ρ i)

/-- A common assigned active sum, not equality of four areas, is the
cross-shape assignment input. R is squared dimensional resultant; c,d are
twice one plus the cosines at the active and mirror ends. -/
theorem finish {v z : Face → Point} (hv : AffineIndependent ℝ v)
    (hz : AffineIndependent ℝ z) (hV : volume v = volume z) (hE : heatEdge v = heatEdge z)
    (ρ τ : Equiv.Perm Face) (R c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0)
    (hR1 : AreaNormals.Cofactor.pairResultantSq v hv ρ = R)
    (hR2 : AreaNormals.Cofactor.pairResultantSq z hz τ = R)
    (sortA : areas v ρ 0 ≤ areas v ρ 1 ∧ areas v ρ 2 ≤ areas v ρ 3)
    (sortB : areas z τ 0 ≤ areas z τ 1 ∧ areas z τ 2 ≤ areas z τ 3)
    (activeSum : areas v ρ 0 + areas v ρ 1 = areas z τ 0 + areas z τ 1)
    (surface : (areas v ρ 0 + areas v ρ 1) + (areas v ρ 2 + areas v ρ 3) =
               (areas z τ 0 + areas z τ 1) + (areas z τ 2 + areas z τ 3))
    (aa : c * (areas v ρ 0 * areas v ρ 1) = (areas v ρ 0 + areas v ρ 1)^2 - R)
    (ab : c * (areas z τ 0 * areas z τ 1) = (areas z τ 0 + areas z τ 1)^2 - R)
    (ma : d * (areas v ρ 2 * areas v ρ 3) = (areas v ρ 2 + areas v ρ 3)^2 - R)
    (mb : d * (areas z τ 2 * areas z τ 3) = (areas z τ 2 + areas z τ 3)^2 - R) :
    ∃ e : Point ≃ᵢ Point, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range z) := by
  have ms : areas v ρ 2 + areas v ρ 3 = areas z τ 2 + areas z τ 3 := by linarith
  rw [activeSum] at aa
  rw [ms] at ma
  have a := ordered_pair sortA.1 sortB.1 activeSum (mul_left_cancel₀ hc (aa.trans ab.symm))
  have m := ordered_pair sortA.2 sortB.2 ms (mul_left_cancel₀ hd (ma.trans mb.symm))
  have ha : ∀ i, faceArea v (ρ i) = faceArea z (τ i) := by
    intro i
    fin_cases i
    · exact a.1
    · exact a.2
    · exact m.1
    · exact m.2
  apply PairedAreas.congruent_of_paired_areas hv hz hV hE ρ τ ha
  have h := hR1.trans hR2.symm
  unfold AreaNormals.Cofactor.pairResultantSq at h
  rw [ha 0, ha 1] at h
  linarith only [h]

end HearingTetrahedra.ActiveRow.Comparison
