import HearingTetrahedra.LowContactFormula.PairFormula
import HearingTetrahedra.LowContactFormula.SingletonPole

/-!
# The transverse density of a singleton diameter

The symmetric density of the three labels opposite a singleton is analytic between the walls and has
the explicit simple pole at every nearest wall.
-/

noncomputable section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.LowContactFormula

open TetraGram CumulativeOrders ContactTypes LowContact LowContactGerm
  GermFormula.BlockAmplitude

variable {a : Fin 4 → Point} {e : Fin 2 → Point} {α : Fin 3 → ℝ}

/-! ### The symmetric density -/

/-- The analytic extension of the density in units of the plane. -/
def planeExtension (a : Fin 4 → Point) (e : Fin 2 → Point) (z : ℂ × ℂ) : ℂ :=
  densityExtension 0 (triple a) ((1 / 2 : ℝ) • a 0) e
    ((‖a 0‖ / 2 : ℝ) * z.1, (‖a 0‖ / 2 : ℝ) * z.2)

/-- The symmetric density, with a constant factor. -/
def symmetricDensity (a : Fin 4 → Point) (e : Fin 2 → Point) (κ : ℝ) (z : ℂ × ℂ) : ℂ :=
  κ * (planeExtension a e z + planeExtension a e (-z.1, -z.2))

/-- The symmetric density is even. -/
theorem symmetricDensity_neg (a : Fin 4 → Point) (e : Fin 2 → Point) (κ : ℝ) (x y : ℂ) :
    symmetricDensity a e κ (-x, -y) = symmetricDensity a e κ (x, y) := by
  simp only [symmetricDensity, neg_neg]
  rw [add_comm]

/-- Strictly between all walls. -/
def Between (a : Fin 4 → Point) (α : Fin 3 → ℝ) (z : ℝ × ℝ) : Prop :=
  ∀ i, |z.1 * Real.cos (α i) + z.2 * Real.sin (α i)| < tripleWall a i

/-- The region between the walls is symmetric. -/
theorem Between.neg {z : ℝ × ℝ} (h : Between a α z) : Between a α (-z) := fun i => by
  have h1 : (-z).1 * Real.cos (α i) + (-z).2 * Real.sin (α i) =
      -(z.1 * Real.cos (α i) + z.2 * Real.sin (α i)) := by
    rw [Prod.fst_neg, Prod.snd_neg]
    ring
  rw [h1, abs_neg]
  exact h i

/-- Between the walls the drift of the three labels is strict. -/
theorem TripleFrame.isStrict (F : TripleFrame a e α) (ha : ∑ i, a i = 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) {z : ℝ × ℝ} (h : Between a α z) :
    IsStrict (triple a) (tripleDrift a (frameShift e (unitShift a z))) :=
  triple_strict ha (frameShift_perp F.perp _) fun i => F.between hm (h i)

/-- **The extension is analytic between the walls.** -/
theorem planeExtension_analytic (F : TripleFrame a e α) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) {z : ℝ × ℝ} (h : Between a α z) :
    AnalyticAt ℂ (planeExtension a e) (z.1, z.2) ∧
      planeExtension a e (z.1, z.2) = (planeDensity a e z : ℂ) := by
  have h1 := analyticAt_densityExtension (0 : Fin 3) (b := triple a) (fun j => ha0 _)
    ((1 / 2 : ℝ) • a 0) F.orthonormal
    (fun x => exponent_triple_univ ha (frameShift_perp F.perp x)) (x₀ := unitShift a z)
    (F.isStrict ha hm h)
  have h2 : (((‖a 0‖ / 2 : ℝ) : ℂ) * (z.1 : ℂ), ((‖a 0‖ / 2 : ℝ) : ℂ) * (z.2 : ℂ)) =
      (((unitShift a z).1 : ℂ), ((unitShift a z).2 : ℂ)) := by
    simp only [unitShift]
    push_cast
    rfl
  constructor
  · refine AnalyticAt.fun_comp (g := densityExtension 0 (triple a) ((1 / 2 : ℝ) • a 0) e)
      (f := fun z : ℂ × ℂ => (((‖a 0‖ / 2 : ℝ) : ℂ) * z.1, ((‖a 0‖ / 2 : ℝ) : ℂ) * z.2)) ?_
      ((analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd))
    beta_reduce
    rw [h2]
    exact h1.1
  · rw [planeExtension, h2]
    exact h1.2

/-- **The symmetric density is analytic between the walls.** -/
theorem symmetricDensity_analytic (F : TripleFrame a e α) (ha : ∑ i, a i = 0)
    (ha0 : ∀ i, a i ≠ 0) (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (κ : ℝ) {z : ℝ × ℝ}
    (h : Between a α z) : AnalyticAt ℂ (symmetricDensity a e κ) (z.1, z.2) ∧
      symmetricDensity a e κ (z.1, z.2) =
        ((κ * (planeDensity a e z + planeDensity a e (-z)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := planeExtension_analytic F ha ha0 hm h
  obtain ⟨h3, h4⟩ := planeExtension_analytic F ha ha0 hm h.neg
  have h5 : (((-z).1 : ℂ), ((-z).2 : ℂ)) = (-(z.1 : ℂ), -(z.2 : ℂ)) := by
    rw [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, Complex.ofReal_neg]
  rw [h5] at h3 h4
  constructor
  · refine analyticAt_const.mul (h1.add ?_)
    exact AnalyticAt.fun_comp (g := planeExtension a e) (f := fun z : ℂ × ℂ => (-z.1, -z.2)) h3
      (analyticAt_fst.neg.prod analyticAt_snd.neg)
  · rw [symmetricDensity]
    change (κ : ℂ) * (planeExtension a e (z.1, z.2) + planeExtension a e (-(z.1 : ℂ), -(z.2 : ℂ))) =
      _
    rw [h2, h4]
    push_cast
    rfl

/-! ### Change of the active label -/

/-- The labels with the label `i + 1` in the first place. -/
def activated (a : Fin 4 → Point) (i : Fin 3) (l : Fin 4) : Point := a (Equiv.swap 1 i.succ l)

/-- A change of the active label fixes the singleton. -/
theorem activated_zero (a : Fin 4 → Point) (i : Fin 3) : activated a i 0 = a 0 := by
  have h : ∀ i : Fin 3, (Equiv.swap (1 : Fin 4) i.succ) 0 = 0 := by decide
  rw [activated, h]

/-- A change of the active label exchanges two of the three labels. -/
theorem triple_activated (a : Fin 4 → Point) (i j : Fin 3) :
    triple (activated a i) j = triple a (Equiv.swap 0 i j) := by
  have h : ∀ i j : Fin 3, (Equiv.swap (1 : Fin 4) i.succ) j.succ = (Equiv.swap 0 i j).succ := by
    decide
  rw [triple, activated, h, triple]

/-- The sum of the labels remains zero after a change of the active label. -/
theorem sum_activated (ha : ∑ i, a i = 0) (i : Fin 3) : ∑ l, activated a i l = 0 :=
  (Equiv.sum_comp (Equiv.swap 1 i.succ) a).trans ha

/-- A change of the active label exchanges two wall distances. -/
theorem tripleWall_activated (a : Fin 4 → Point) (i j : Fin 3) :
    tripleWall (activated a i) j = tripleWall a (Equiv.swap 0 i j) := by
  rw [tripleWall, tripleWall, tripleExcess, tripleExcess, triple_activated, activated_zero]

/-- The density between the walls does not depend on the active label. -/
theorem planeDensity_activated (F : TripleFrame a e α) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (i : Fin 3) {z : ℝ × ℝ} (h : Between a α z) :
    planeDensity (activated a i) e z = planeDensity a e z := by
  have h1 : unitShift (activated a i) z = unitShift a z := by
    rw [unitShift, unitShift, activated_zero]
  have h2 : triple (activated a i) = fun j => triple a (Equiv.swap 0 i j) :=
    funext (triple_activated a i)
  rw [planeDensity, planeDensity, h1, h2, tripleDrift, activated_zero]
  exact blockDensity_comp (Equiv.swap 0 i) 0 0 (fun j => ha0 _)
    (exponent_triple_univ ha (frameShift_perp F.perp _)) (F.isStrict ha hm h)

/-- The first vector of the frame at a nearest wall is strictly between the other walls. -/
private theorem nearest_lt {d θ φ w : ℝ} (hd : 0 < d) (hdw : d ≤ w)
    (h : Real.sin (θ - φ) ≠ 0) :
    |d * Real.cos θ * Real.cos φ + d * Real.sin θ * Real.sin φ| < w := by
  have h1 : d * Real.cos θ * Real.cos φ + d * Real.sin θ * Real.sin φ = d * Real.cos (θ - φ) := by
    rw [Real.cos_sub]
    ring
  have h2 : |Real.cos (θ - φ)| < 1 := by
    have h3 := Real.sin_sq_add_cos_sq (θ - φ)
    have h4 : 0 < Real.sin (θ - φ) ^ 2 := by positivity
    rw [← sq_lt_one_iff_abs_lt_one]
    linarith
  rw [h1, abs_mul, abs_of_pos hd]
  exact (mul_lt_of_lt_one_right hd h2).trans_le hdw

/-- **The pole of the symmetric density at a nearest wall.** -/
theorem symmetricDensity_pole (hr : PlanarRecordLimit) (hk : PlanarKernelLimit)
    (F : TripleFrame a e α) (hA : a 0 ≠ 0) (ha : ∑ i, a i = 0) (ha0 : ∀ i, a i ≠ 0)
    (hm : ∀ i, 0 < gramMinor (a 0) (triple a i)) (hsin : ∀ i j, i ≠ j → Real.sin (α i - α j) ≠ 0)
    (i : Fin 3) (m₂ : 0 < gramMinor (activated a i 2) (activated a i 3))
    (hd : 0 < tripleWall a i) (hmin : ∀ j, tripleWall a i ≤ tripleWall a j) (κ : ℝ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ g : ℂ × ℂ → ℂ,
      AnalyticAt ℂ g ((tripleWall a i * Real.cos (α i) : ℝ),
        (tripleWall a i * Real.sin (α i) : ℝ)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (tripleWall a i * Real.cos (α i), tripleWall a i * Real.sin (α i)),
        z.1 * Real.cos (α i) + z.2 * Real.sin (α i) < tripleWall a i →
          symmetricDensity a e κ (z.1, z.2) =
            ((κ * (4 * (‖activated a i 1‖ ^ 2 *
              √(gramMinor (activated a i 2) (activated a i 3)) /
                √(gramMinor (activated a i 0) (activated a i 1)) *
              pairDensity (activated a i 2) (activated a i 3)
                (√(keyOffset (activated a i 0) (activated a i 1) (activated a i 2)
                  (activated a i 3)) + ε * √(keySlope (activated a i 0) (activated a i 1)
                    (activated a i 2) (activated a i 3)) *
                  (z.2 * Real.cos (α i) - z.1 * Real.sin (α i))))) /
              (tripleWall a i - (z.1 * Real.cos (α i) + z.2 * Real.sin (α i))) : ℝ) : ℂ) +
            g (z.1, z.2) := by
  have hw : tripleWall (activated a i) 0 = tripleWall a i := by
    rw [tripleWall_activated, Equiv.swap_apply_left]
  have hα : α (Equiv.swap 0 i 0) = α i := by
    rw [Equiv.swap_apply_left]
  have hG : TripleFrame (activated a i) e fun j => α (Equiv.swap 0 i j) := F.relabel i
  have key := exists_first_pole hr hk hG (by rwa [activated_zero]) (sum_activated ha i)
    (fun l => ha0 _) (fun j => by rw [activated_zero, triple_activated]; exact hm _) m₂
    (by rwa [hw]) (fun j hj => by
      rw [hw, tripleWall_activated]
      have h1 : i ≠ Equiv.swap 0 i j := fun h' => hj (by
        have h2 := congrArg (Equiv.swap 0 i) h'
        rwa [Equiv.swap_apply_right, Equiv.swap_apply_self, eq_comm] at h2)
      have h3 := nearest_lt hd (hmin (Equiv.swap 0 i j)) (hsin _ _ h1)
      simpa only [hα] using h3)
  rw [hw, hα] at key
  obtain ⟨ε, hε, g, hg, h⟩ := key
  refine ⟨ε, hε, fun z => κ * g z, analyticAt_const.mul hg, ?_⟩
  -- near the point of tangency the inner side is between all walls
  have hbet : ∀ᶠ z : ℝ × ℝ in
      𝓝 (tripleWall a i * Real.cos (α i), tripleWall a i * Real.sin (α i)),
      z.1 * Real.cos (α i) + z.2 * Real.sin (α i) < tripleWall a i → Between a α z := by
    have hc (j : Fin 3) : Continuous fun z : ℝ × ℝ =>
        z.1 * Real.cos (α j) + z.2 * Real.sin (α j) := by fun_prop
    have h1 : ∀ j, ∀ᶠ z : ℝ × ℝ in
        𝓝 (tripleWall a i * Real.cos (α i), tripleWall a i * Real.sin (α i)),
        z.1 * Real.cos (α i) + z.2 * Real.sin (α i) < tripleWall a i →
          |z.1 * Real.cos (α j) + z.2 * Real.sin (α j)| < tripleWall a j := by
      intro j
      by_cases hj : j = i
      · subst hj
        have h2 : -tripleWall a j < tripleWall a j * Real.cos (α j) * Real.cos (α j) +
            tripleWall a j * Real.sin (α j) * Real.sin (α j) := by
          have h3 := Real.cos_sq_add_sin_sq (α j)
          have h4 : tripleWall a j * Real.cos (α j) * Real.cos (α j) +
              tripleWall a j * Real.sin (α j) * Real.sin (α j) = tripleWall a j := by
            linear_combination tripleWall a j * h3
          rw [h4]
          linarith
        filter_upwards [(hc j).continuousAt.eventually_const_lt h2] with z hz hlt
        exact abs_lt.mpr ⟨hz, hlt⟩
      · have h2 := nearest_lt hd (hmin j) (hsin i j (Ne.symm hj))
        filter_upwards [((hc j).abs).continuousAt.eventually_lt_const h2] with z hz _
        exact hz
    filter_upwards [eventually_all.mpr h1] with z hz hlt j
    exact hz j hlt
  filter_upwards [h, hbet] with z h1 h2 hlt
  have hb := h2 hlt
  rw [(symmetricDensity_analytic F ha ha0 hm κ hb).2, Complex.ofReal_mul,
    ← planeDensity_activated F ha ha0 hm i hb, ← planeDensity_activated F ha ha0 hm i hb.neg,
    h1 hlt, mul_add, ← Complex.ofReal_mul]
  exact congrArg₂ (· + ·) (congrArg _ (mul_div_assoc κ _ _).symm) rfl

end HearingTetrahedra.LowContactFormula
