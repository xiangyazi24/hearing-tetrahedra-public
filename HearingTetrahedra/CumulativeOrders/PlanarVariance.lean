import HearingTetrahedra.ContactTypes.Certificates
import Mathlib.Tactic.Module

/-! # Planar variance via a null direction of the affine mean
The planar disk argument includes collinear triples and coincident points. -/
noncomputable section
namespace HearingTetrahedra.CumulativeOrders.PlanarComparison
open TetraGram ContactTypes
open scoped BigOperators RealInnerProductSpace

/-- The second moment about a center splits into variance and mean displacement. -/
theorem parallel_axis (p : Fin 4 → Point) (w : Fin 4 → ℝ)
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (c : Point) :
    variance p w + ‖mean p w - c‖^2 = ∑ i, w i * ‖p i - c‖^2 := by
  have ht (i : Fin 4) : w i * ‖p i - c‖^2 =
      w i * ‖p i‖^2 + w i * ‖c‖^2 - 2 * ⟪w i • p i, c⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_left]; ring
  have hsum : (∑ i, w i * ‖p i - c‖ ^ 2) =
      (∑ i, w i * ‖p i‖ ^ 2) + ‖c‖ ^ 2 - 2 * ⟪mean p w, c⟫ := by
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw.2, one_mul, ← sum_inner, mean]
  rw [hsum, norm_sub_sq_real]
  unfold variance mean
  ring

/-- It suffices that the ball contain the positive-mass points. -/
theorem bound_about (p : Fin 4 → Point) {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (c : Point) (r : ℝ)
    (h : ∀ i, 0 < w i → ‖p i-c‖ ≤ r) :
    variance p w + ‖mean p w - c‖^2 ≤ r^2 := by
  rw [parallel_axis p w hw c]
  calc _ ≤ ∑ i, w i * r^2 := by
         apply Finset.sum_le_sum
         intro i _
         rcases eq_or_lt_of_le (hw.1 i) with he | hp
         · simp [← he]
         · exact mul_le_mul_of_nonneg_left
             (pow_le_pow_left₀ (norm_nonneg _) (h i hp) 2) hp.le
       _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- At the upper variance bound the weighted mean is the enclosing center. -/
theorem mean_at_peak (p : Fin 4 → Point) {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (c : Point) (r : ℝ)
    (h : Encloses p c r) (he : variance p w = r^2) : mean p w = c := by
  have hb := bound_about p hw c r (fun i _ => h i)
  rw [he] at hb
  have hn : ‖mean p w-c‖ = 0 := by nlinarith [sq_nonneg ‖mean p w-c‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- On a null direction with zero total mass the second moment is affine. -/
theorem variance_null_line (p : Fin 4 → Point) (w n : Fin 4 → ℝ) (t : ℝ)
    (hn : ∑ i, n i • p i = 0) :
    variance p (fun i => w i + t*n i) =
      variance p w + t*(∑ i, n i * ‖p i‖^2) := by
  have hm : mean p (fun i => w i + t*n i) = mean p w := by
    simp only [mean, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      hn, smul_zero, add_zero]
  unfold variance
  rw [hm]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Move to the first exhausted weight in an ascent direction. -/
theorem face_ascent (p : Fin 4 → Point) {w n : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hs : ∑ i, n i = 0)
    (hm : ∑ i, n i • p i = 0) (hneg : ∃ i, n i < 0)
    (hslope : 0 ≤ ∑ i, n i * ‖p i‖^2) :
    ∃ v ∈ stdSimplex ℝ (Fin 4), (∃ i, v i = 0) ∧ variance p w ≤ variance p v := by
  classical
  let I := Finset.univ.filter (fun i => n i < 0)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := I.exists_min_image (fun i => w i / (-n i)) hI
  have hjn := (Finset.mem_filter.mp hj).2
  let t := w j / (-n j)
  have ht : 0 ≤ t := div_nonneg (hw.1 j) (neg_pos.mpr hjn).le
  let v := fun i => w i + t*n i
  have hv : v ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : n i < 0
      · have hle : t ≤ w i / (-n i) :=
          hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
        have hmul := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
        dsimp [v]; linarith
      · exact add_nonneg (hw.1 i) (mul_nonneg ht (le_of_not_gt hi))
    · simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hs]
  refine ⟨v,hv,⟨j,?_⟩,?_⟩
  · dsimp [v,t]
    field_simp [ne_of_lt hjn]
    ring
  · change variance p w ≤ variance p (fun i => w i + t*n i)
    rw [variance_null_line p w n t hm]
    exact le_add_of_nonneg_right (mul_nonneg ht hslope)

/-- A nonzero affine dependence lets every simplex variance be dominated on
a proper face of the simplex, even when the initial weight has a zero entry. -/
theorem face_of_dependence (p : Fin 4 → Point) {w n : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hs : ∑ i, n i = 0)
    (hm : ∑ i, n i • p i = 0) (hne : ∃ i, n i ≠ 0) :
    ∃ v ∈ stdSimplex ℝ (Fin 4), (∃ i, v i = 0) ∧ variance p w ≤ variance p v := by
  classical
  have hasNeg (l : Fin 4 → ℝ) (hl : ∑ i, l i = 0) (hne' : ∃ i, l i ≠ 0) :
      ∃ i, l i < 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hne'
    have hh := Finset.single_le_sum (s := Finset.univ) (f := l)
      (fun j _ => h j) (Finset.mem_univ i)
    exact hi (le_antisymm (by simpa only [hl] using hh) (h i))
  by_cases h : 0 ≤ ∑ i, n i * ‖p i‖^2
  · exact face_ascent p hw hs hm (hasNeg n hs hne) h
  · let l := fun i => -n i
    have hl : ∑ i, l i = 0 := by simp [l,hs]
    have hml : ∑ i, l i • p i = 0 := by simp [l,neg_smul,hm]
    have hnl : ∃ i, l i ≠ 0 := by simpa [l] using hne
    apply face_ascent p hw hl hml (hasNeg l hl hnl)
    simp only [l, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
    exact le_of_lt (lt_of_not_ge h)

/-- Four coplanar vertices, expressed by their affine dependence, have all
simplex variances bounded by r² if the four omitted-vertex triples fit balls. -/
theorem variance_of_triples (p : Fin 4 → Point) (r : ℝ)
    (hd : ∃ n : Fin 4 → ℝ, (∑ i, n i) = 0 ∧ (∑ i, n i • p i) = 0 ∧ ∃ i, n i ≠ 0)
    (hb : ∀ j, ∃ c : Point, ∀ i, i ≠ j → ‖p i - c‖ ≤ r)
    {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4)) : variance p w ≤ r^2 := by
  obtain ⟨n,hns,hnm,hn⟩ := hd
  obtain ⟨v,hv,⟨j,hj⟩,he⟩ := face_of_dependence p hw hns hnm hn
  obtain ⟨c,hc⟩ := hb j
  have hh := bound_about p hv c r (fun i hi => hc i (fun h => by
    subst i
    rw [hj] at hi
    exact lt_irrefl _ hi))
  exact he.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hh)

/-- The alternating row is the third cumulative order. -/
def alt (Z X Y : Point) : Fin 4 → Point := ![0,X,X-Y,Z-Y]

/-- Each omitted-vertex triple has an explicit enclosing center. -/
theorem alt_triples {Z X Y O : Point} {r : ℝ}
    (h0 : ‖(0:Point)-O‖ ≤ r) (hx : ‖X-O‖ ≤ r) (hz : ‖Z-O‖ ≤ r)
    (hy : ‖Y-O‖ ≤ r) (hc : ‖(Z-Y)-O‖ ≤ r) :
    ∀ j : Fin 4, ∃ c : Point, ∀ i, i≠j → ‖alt Z X Y i - c‖ ≤ r := by
  have transfer {v q : Point} (e : v=q) (hq : ‖q‖≤r) : ‖v‖≤r := e.symm ▸ hq
  have neg {v q : Point} (e : v= -q) (hq : ‖q‖≤r) : ‖v‖≤r := by rwa [e,norm_neg]
  intro j
  fin_cases j
  · refine ⟨X+Z-Y-O,?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact neg (q:=(Z-Y)-O) (by change X-(X+Z-Y-O) = -((Z-Y)-O); module) hc
    · exact neg (q:=Z-O) (by change (X-Y)-(X+Z-Y-O) = -(Z-O); module) hz
    · exact neg (q:=X-O) (by change (Z-Y)-(X+Z-Y-O) = -(X-O); module) hx
  · refine ⟨O-Y,?_⟩
    intro i hi
    fin_cases i
    · exact transfer (q:=Y-O) (by change 0-(O-Y)=Y-O; module) hy
    · exact False.elim (hi rfl)
    · exact transfer (q:=X-O) (by change (X-Y)-(O-Y)=X-O; module) hx
    · exact transfer (q:=Z-O) (by change (Z-Y)-(O-Y)=Z-O; module) hz
  · refine ⟨O,?_⟩
    intro i hi
    fin_cases i
    · exact h0
    · exact hx
    · exact False.elim (hi rfl)
    · exact hc
  · refine ⟨X-O,?_⟩
    intro i hi
    fin_cases i
    · exact neg (q:=X-O) (by change 0-(X-O)=-(X-O); module) hx
    · exact neg (q:=(0:Point)-O) (by change X-(X-O)=-(0-O); module) h0
    · exact neg (q:=Y-O) (by change (X-Y)-(X-O)=-(Y-O); module) hy
    · exact False.elim (hi rfl)

/-- Explicit dependence for a coplanar insertion. The last two coefficients sum
to one, so unequal points, nonzero areas or nonzero weights are not required. -/
theorem alt_dependence (Z X : Point) (u v : ℝ) :
    ∃ n : Fin 4 → ℝ, (∑ i, n i) = 0 ∧
      (∑ i, n i • alt Z X (u • X + v • Z) i) = 0 ∧ ∃ i, n i ≠ 0 := by
  let n : Fin 4 → ℝ := ![-u-v,u+v-1,1-v,v]
  refine ⟨n,?_,?_,?_⟩
  · simp [n,Fin.sum_univ_four]
    ring
  · simp [n,alt,Fin.sum_univ_four]
    module
  · by_cases h : v=0
    · exact ⟨2,by simp [n,h]⟩
    · exact ⟨3,h⟩

/-- Every weight, not only a variance maximizer, obeys the planar disk bound. -/
theorem planar_bound {Z X Y O : Point} {r : ℝ} (hp : ∃ u v : ℝ, Y=u • X+v • Z)
    (h0 : ‖(0:Point)-O‖ ≤ r) (hx : ‖X-O‖ ≤ r) (hz : ‖Z-O‖ ≤ r)
    (hy : ‖Y-O‖ ≤ r) (hc : ‖(Z-Y)-O‖ ≤ r)
    {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4)) : variance (alt Z X Y) w ≤ r^2 := by
  obtain ⟨u,v,rfl⟩ := hp
  exact variance_of_triples _ r (alt_dependence Z X u v) (alt_triples h0 hx hz hy hc) hw

end HearingTetrahedra.CumulativeOrders.PlanarComparison
