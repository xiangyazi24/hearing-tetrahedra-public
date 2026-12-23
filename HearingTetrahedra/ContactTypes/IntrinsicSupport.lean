import HearingTetrahedra.ContactTypes.StrictSlack

/-!
# Intrinsic barycentric support of the physical cumulative orders

The three rows have their own attained minimum balls, including the losers.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- Squared-distance average around an arbitrary center, relative to the weighted mean. -/
private theorem parallel_axes (p : Face → Point) (w : Face → ℝ)
    (hs : ∑ i, w i = 1) (a : Point) :
    variance p w = (∑ i, w i * ‖p i - a‖ ^ 2) - ‖mean p w - a‖ ^ 2 := by
  have ht (i : Face) : w i * ‖p i - a‖ ^ 2 =
      w i * ‖p i‖ ^ 2 + w i * ‖a‖ ^ 2 - 2 * ⟪w i • p i, a⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  have hsum : (∑ i, w i * ‖p i - a‖ ^ 2) =
      (∑ i, w i * ‖p i‖ ^ 2) + ‖a‖ ^ 2 - 2 * ⟪mean p w, a⟫ := by
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs, one_mul, ← sum_inner, mean]
  rw [hsum, norm_sub_sq_real]
  unfold variance mean
  ring

/-- A same-radius enclosing center must coincide with the certified mean. -/
theorem Row.center_eq {p : Face → Point} (h : Row p) {a : Point}
    (ha : CumulativeOrders.Encloses p a h.radius) : mean p h.weight = a := by
  have term (i : Face) : h.weight i * ‖p i - mean p h.weight‖ ^ 2 =
      h.weight i * h.radius ^ 2 := by
    by_cases hp : 0 < h.weight i
    · rw [h.touches i hp]
    · rw [le_antisymm (le_of_not_gt hp) (h.simplex.1 i)]
      simp
  have hV : variance p h.weight = h.radius ^ 2 := by
    rw [parallel_axes p h.weight h.simplex.2 (mean p h.weight)]
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
      term, ← Finset.sum_mul, h.simplex.2, one_mul]
  have hbound : ∑ i, h.weight i * ‖p i - a‖ ^ 2 ≤ h.radius ^ 2 := by
    calc
      _ ≤ ∑ i, h.weight i * h.radius ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (h.simplex.1 i)
      _ = _ := by rw [← Finset.sum_mul, h.simplex.2, one_mul]
  have he := parallel_axes p h.weight h.simplex.2 a
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [hbound, he, hV, norm_nonneg (mean p h.weight - a)]

/-- Affine independence makes every optimizer's barycentric coordinates intrinsic. -/
theorem Row.weight_eq {p : Face → Point} (hp : AffineIndependent ℝ p)
    (h g : Row p) : h.weight = g.weight := by
  have hr := h.minimum.unique g.minimum
  have hc : mean p h.weight = mean p g.weight :=
    h.center_eq (by simpa only [hr] using g.encloses)
  funext i
  exact hp.eq_of_sum_eq_sum (s := Finset.univ) (h.simplex.2.trans g.simplex.2.symm)
    hc i (Finset.mem_univ i)

/-- For each order the first, second and last incoming face determine the labeled frame. -/
private def faceOrder : Fin 3 → Equiv.Perm Face :=
  ![Equiv.refl _, Equiv.swap 2 3, (Equiv.swap 1 2).trans (Equiv.swap 1 3)]

/-- Each unscaled row is the physical area return chart for its own choice of labels. -/
private theorem points_frame (v : Face → Point) (k : Fin 3) :
    points v k =
      ![0, steps v (faceOrder k 0), steps v (faceOrder k 0) + steps v (faceOrder k 1),
        -steps v (faceOrder k 2)] := by
  have hb : steps v 0 + steps v 1 + steps v 2 + steps v 3 = 0 := by
    have he := congrArg (toLp 2) (AreaNormals.outward_balance v (Equiv.refl Face))
    simpa [steps, Equiv.refl_apply, toLp_add, toLp_zero] using he
  have hl := eq_neg_of_add_eq_zero_right hb
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [points, CumulativeOrders.cumulativeOrdersOfSteps, CumulativeOrders.cumulativeOrders, faceOrder, Equiv.swap_apply_def,
      Matrix.cons_val, hl]

/-- All three physical cumulative families are affinely independent, not only winning ones. -/
theorem points_affineIndependent (v : Face → Point) (hv : AffineIndependent ℝ v) (k : Fin 3) :
    AffineIndependent ℝ (points v k) := by
  let c := (3 * volume v)⁻¹
  let σ := faceOrder k
  let F : Point →ₗ[ℝ] Point := c • LinearMap.id
  apply (AffineIndependent.of_comp F.toAffineMap)
  have hs (i : Face) : toLp 2 (CumulativeOrders.outwardGradient v i) = c • steps v i := by
    rw [CumulativeOrders.outwardGradient_eq_outwardArea v hv, toLp_smul]
    rfl
  have he : F.toAffineMap ∘ points v k =
      (![0,(CumulativeOrders.returnFrame v σ).2.1,(CumulativeOrders.returnFrame v σ).1,(CumulativeOrders.returnFrame v σ).2.2] : Face → Point) := by
    rw [points_frame]
    funext j
    fin_cases j <;>
      simp [F, σ, CumulativeOrders.returnFrame, Function.comp_apply, hs, smul_add, smul_neg, Matrix.cons_val]
  rw [he]
  exact CumulativeOrders.returnFrame_affineIndependent v hv σ

/-- Every positive ball at the attained radius has the certified strictly positive weights. -/
private theorem positive_weights_of_ball {p : Face → Point} (hp : AffineIndependent ℝ p)
    (h : Row p) {O : Point} (B : CumulativeOrders.PositiveBall p O h.radius) : ∀ i, 0 < h.weight i := by
  obtain ⟨hb,w,hw,h₁,hO⟩ := B
  let g : Row p := {
    weight := w
    simplex := ⟨fun i => (hw i).le,h₁⟩
    radius := h.radius
    encloses := by
      intro i
      change ‖p i - ∑ j, w j • p j‖ ≤ h.radius
      rw [hO, hb]
    touches := by
      intro i _
      change ‖p i - ∑ j, w j • p j‖ = h.radius
      rw [hO, hb] }
  have he : h.weight = w := h.weight_eq hp g
  simpa only [he] using hw

/-- The simplex definition and the attained-winner definition classify exactly the same shapes. -/
theorem strict_iff_shapeStrictMaxCount {v : Face → Point} (hv : AffineIndependent ℝ v) (m : ℕ) :
    Interior v m ↔ CumulativeOrders.AltitudeOrders.ShapeStrictMaxCount v m := by
  classical
  refine ⟨Interior.toMaxCount, ?_⟩
  intro h
  obtain ⟨r,I,hr,hcard,hwin,hpos⟩ := h
  have he (k : Fin 3) : r k = (certificate v k).radius := (hr k).unique (certificate v k).minimum
  have hI : I = winners v := by
    ext k
    simp [hwin k, winners, he]
  refine ⟨hI ▸ hcard, ?_⟩
  intro k hk
  obtain ⟨O,hO⟩ := hpos k (hI.symm ▸ hk)
  exact positive_weights_of_ball (points_affineIndependent v hv k) (certificate v k) (by
    change CumulativeOrders.PositiveBall
      (CumulativeOrders.cumulativeOrdersOfSteps (fun i => toLp 2 (AreaNormals.outwardAreaVector v i)) k)
      O (certificate v k).radius
    simpa only [he k] using hO)

/-- Minimum radii of the two grouped rows and the strict gap of the alternating row,
from the diameter comparison. Coordinates have been divided by the nonzero
diameter length. -/
theorem midpoint_pair_gap (D : CumulativeOrders.FourDiameterComparison) {X Y Z : Point}
    (hZ : ‖Z‖ = 1) (hI : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (hx : ‖X - (1/2 : ℝ) • Z‖ ≤ 1/2) (hy : ‖Y - (1/2 : ℝ) • Z‖ ≤ 1/2)
    (r : Fin 3 → ℝ) (hr : ∀ k, CumulativeOrders.MinimumRadius (CumulativeOrders.cumulativeOrders Z X Y k) (r k)) :
    r 0 = 1/2 ∧ r 1 = 1/2 ∧ r 2 < 1/2 := by
  have hc : Z - Y - (1/2 : ℝ) • Z = -(Y - (1/2 : ℝ) • Z) := by module
  have hy' : ‖(Z-Y) - (1/2 : ℝ) • Z‖ ≤ 1/2 := by
    rw [hc, norm_neg]
    exact hy
  exact ⟨(hr 0).unique (CumulativeOrders.minimumRadius_diameter hZ hx hy),
    (hr 1).unique (CumulativeOrders.minimumRadius_diameter hZ hx hy'), D Z X Y (r 2) hZ hI hx hy (hr 2)⟩

/-- True triangle comparison determines both equal attained radii and excludes the
alternating row even when a fourth contact has zero weight. -/
theorem triangle_pair_gap (T : CumulativeOrders.FourTriangleComparison) {X Y Z O : Point} {R : ℝ}
    (hI : AffineIndependent ℝ (![0,X,Z,Y] : Face → Point))
    (hB : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R)
    (hY : ‖Y-O‖ ≤ R) (hC : ‖(Z-Y)-O‖ ≤ R)
    (r : Fin 3 → ℝ) (hr : ∀ k, CumulativeOrders.MinimumRadius (CumulativeOrders.cumulativeOrders Z X Y k) (r k)) :
    r 0 = R ∧ r 1 = R ∧ r 2 < R := by
  exact ⟨(hr 0).unique (CumulativeOrders.minimumRadius_positive_triangle hB hY),
    (hr 1).unique (CumulativeOrders.minimumRadius_positive_triangle hB hC), T Z X Y O R (r 2) hI hB hY hC (hr 2)⟩

/-- For the two triangle-support rows, the four-contact test is exactly the touch
of the additional vertex. In the appropriate chart this distinguishes the types `triangle false` and `triangle true`. -/
theorem triangle_extra_iff {X Y Z O : Point} {R : ℝ}
    (hB : CumulativeOrders.PositiveBall (![0,X,Z] : Fin 3 → Point) O R) :
    (∀ j : Fin 4, ‖(![0,X,Z,Y] : Fin 4 → Point) j - O‖ = R) ↔ ‖Y-O‖ = R := by
  constructor
  · intro h
    exact h 3
  · intro he j
    fin_cases j
    · exact hB.1 0
    · exact hB.1 1
    · exact hB.1 2
    · exact he

/-- The nine alternatives are expressed by chart predicates on the physical normals. -/
def nineGeometricTypes (v : Face → Point) : Prop :=
  Interior v 1 ∨ Interior v 2 ∨ Interior v 3 ∨ Triangle v false ∨ Triangle v true ∨
    Pair v true ∨ Pair v false ∨ Single v true ∨ Single v false

/-- On the four-contact branch the failure of the three strict alternatives
exhibits a maximizing row with a zero coordinate; this includes weak ties. -/
theorem strict_or_zero_winner {v : Face → Point} (h : FourOn v) :
    (Interior v 1 ∨ Interior v 2 ∨ Interior v 3) ∨
    ∃ k ∈ winners v, ∃ j, (certificate v k).weight j = 0 := by
  classical
  by_cases hp : ∀ k ∈ winners v, ∀ j, 0 < (certificate v k).weight j
  · obtain ⟨k,hk,_⟩ := h
    have hlo : 0 < (winners v).card := Finset.card_pos.mpr ⟨k,hk⟩
    have hhi : (winners v).card ≤ 3 := by
      simpa only [Fintype.card_fin] using (Finset.card_le_univ (winners v))
    have hc : (winners v).card = 1 ∨ (winners v).card = 2 ∨ (winners v).card = 3 := by omega
    rcases hc with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨h1,hp⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h2,hp⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h3,hp⟩))
  · push Not at hp
    obtain ⟨k,hk,j,hj⟩ := hp
    exact Or.inr ⟨k,hk,j, le_antisymm hj ((certificate v k).simplex.1 j)⟩

end HearingTetrahedra.ContactTypes
