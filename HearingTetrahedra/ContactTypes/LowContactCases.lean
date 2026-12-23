import HearingTetrahedra.ContactTypes.LowContactDiameters

/-!
# The five geometries with at most three contacts

A nondegenerate tetrahedron without a four-contact maximizing sphere has exactly one of the five
geometries of `LowContactLabel`.  Existence follows from the support count of one maximizing
row.  Uniqueness among the diameter geometries is linear in the Gram matrix of the four steps:
two different complementary pairs with nonnegative dots would make the third resultant vanish,
and a singleton apex has a negative dot with every other step. A proper triangle and a diameter
would share a maximizing row, with three positive weights in one description and two in the
other.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- The linear facts used about the Gram matrix of four balanced steps. -/
private structure StepGram (G : Fin 4 → Fin 4 → ℝ) : Prop where
  symm : ∀ i j, G i j = G j i
  sum : ∀ i, G i 0 + G i 1 + G i 2 + G i 3 = 0
  pos : ∀ i, 0 < G i i
  pair : ∀ j, j ≠ 0 → 0 < G 0 0 + G j j + 2 * G 0 j

/-- The labels `a, b` are `p, q` in one of the two orders. -/
private def SamePair (a b p q : Fin 4) : Prop := a = p ∧ b = q ∨ a = q ∧ b = p

private instance (a b p q : Fin 4) : Decidable (SamePair a b p q) :=
  inferInstanceAs (Decidable (a = p ∧ b = q ∨ a = q ∧ b = p))

/-- The labels form one of the three complementary pairs, in either order. -/
private def PairSplit (a b c d : Fin 4) : Prop :=
    (SamePair a b 0 1 ∧ SamePair c d 2 3) ∨ (SamePair a b 2 3 ∧ SamePair c d 0 1) ∨
    (SamePair a b 0 2 ∧ SamePair c d 1 3) ∨ (SamePair a b 1 3 ∧ SamePair c d 0 2) ∨
    (SamePair a b 0 3 ∧ SamePair c d 1 2) ∨ (SamePair a b 1 2 ∧ SamePair c d 0 3)

private instance (a b c d : Fin 4) : Decidable (PairSplit a b c d) := by
  unfold PairSplit
  infer_instance

/-- The four labels are pairwise distinct. -/
private def Distinct (a b c d : Fin 4) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private instance (a b c d : Fin 4) : Decidable (Distinct a b c d) := by
  unfold Distinct
  infer_instance

/-- Four distinct labels split into one of the three complementary pairs. -/
private theorem pairSplit_of_distinct :
    ∀ a b c d : Fin 4, Distinct a b c d → PairSplit a b c d := by
  decide

/-- The values of a permutation split into one of the three complementary pairs. -/
private theorem pair_cases (ρ : Equiv.Perm (Fin 4)) :
    PairSplit (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  apply pairSplit_of_distinct
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> exact ρ.injective.ne (by decide)

/-- Two complementary pairs with nonnegative dots are the same pair. -/
private theorem StepGram.pairs_eq {G : Fin 4 → Fin 4 → ℝ} (H : StepGram G)
    (h01 : 0 ≤ G 0 1) (h23 : 0 ≤ G 2 3) (ρ : Equiv.Perm (Fin 4))
    (ha : 0 ≤ G (ρ 0) (ρ 1)) (hb : 0 ≤ G (ρ 2) (ρ 3)) :
    (G (ρ 0) (ρ 1) = G 0 1 ∧ G (ρ 2) (ρ 3) = G 2 3) ∨
      (G (ρ 0) (ρ 1) = G 2 3 ∧ G (ρ 2) (ρ 3) = G 0 1) := by
  have s0 := H.sum 0
  have s1 := H.sum 1
  have s2 := H.sum 2
  have s3 := H.sum 3
  have p2 := H.pair 2 (by decide)
  have p3 := H.pair 3 (by decide)
  have e10 := H.symm 1 0
  have e20 := H.symm 2 0
  have e30 := H.symm 3 0
  have e21 := H.symm 2 1
  have e31 := H.symm 3 1
  have e32 := H.symm 3 2
  rcases pair_cases ρ with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
  rw [h0, h1] at ha ⊢ <;> rw [h2, h3] at hb ⊢ <;>
  first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr ⟨by linarith, by linarith⟩

/-- A singleton apex is incompatible with a complementary pair of nonnegative dots. -/
private theorem StepGram.not_apex_pair {G : Fin 4 → Fin 4 → ℝ} (H : StepGram G)
    (h1 : G 1 1 + G 0 1 ≤ 0) (h2 : G 2 2 + G 0 2 ≤ 0) (h3 : G 3 3 + G 0 3 ≤ 0)
    (ρ : Equiv.Perm (Fin 4))
    (ha : 0 ≤ G (ρ 0) (ρ 1)) (hb : 0 ≤ G (ρ 2) (ρ 3)) : False := by
  have p1 := H.pos 1
  have p2 := H.pos 2
  have p3 := H.pos 3
  have e10 := H.symm 1 0
  have e20 := H.symm 2 0
  have e30 := H.symm 3 0
  rcases pair_cases ρ with
    ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
  rw [h0, h1] at ha <;> rw [h2, h3] at hb <;> linarith

/-- The steps of a nondegenerate tetrahedron, in any labeling, have a step Gram matrix. -/
private theorem stepGram {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) :
    StepGram (fun i j => ⟪steps v (σ i), steps v (σ j)⟫) := by
  have hbal := relabel_balance v σ
  have hrow : ∀ τ : Equiv.Perm Face,
      steps v (τ 0) ≠ 0 ∧ steps v (τ 0) + steps v (τ 1) ≠ 0 := by
    intro τ
    have hinj := (chart_indep_rows v hv τ 0).injective
    have h0 : CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ τ) 0 0 = 0 := rfl
    have h1 : CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ τ) 0 1 = steps v (τ 0) := rfl
    have h2 : CumulativeOrders.cumulativeOrdersOfSteps (steps v ∘ τ) 0 2 = steps v (τ 0) + steps v (τ 1) := rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact absurd (hinj (h1.trans (h.trans h0.symm))) (by decide)
    · exact absurd (hinj (h2.trans (h.trans h0.symm))) (by decide)
  refine ⟨fun i j => real_inner_comm _ _, fun i => ?_, fun i => ?_, fun j hj => ?_⟩
  · rw [← inner_add_right, ← inner_add_right, ← inner_add_right, hbal, inner_zero_right]
  · have h := (hrow ((Equiv.swap 0 i).trans σ)).1
    rw [Equiv.trans_apply, Equiv.swap_apply_left] at h
    exact real_inner_self_pos.mpr h
  · have h := (hrow ((Equiv.swap 1 j).trans σ)).2
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm] at h
    have hp := real_inner_self_pos.mpr h
    rw [real_inner_add_add_self] at hp
    linarith

/-- The common weak form of the two complementary-pair geometries. -/
private def WeakPair (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  0 ≤ ⟪steps v (σ 0), steps v (σ 1)⟫ ∧ 0 ≤ ⟪steps v (σ 2), steps v (σ 3)⟫

/-- The common weak form of the two singleton geometries. -/
private def WeakSingleton (v : Face → Point) (σ : Equiv.Perm Face) : Prop :=
  ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) ≤ 0

/-- Two weak complementary-pair geometries have the same two dots. -/
private theorem weakPair_dots {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ τ : Equiv.Perm Face} (hσ : WeakPair v σ) (hτ : WeakPair v τ) :
    (⟪steps v (τ 0), steps v (τ 1)⟫ = ⟪steps v (σ 0), steps v (σ 1)⟫ ∧
        ⟪steps v (τ 2), steps v (τ 3)⟫ = ⟪steps v (σ 2), steps v (σ 3)⟫) ∨
      (⟪steps v (τ 0), steps v (τ 1)⟫ = ⟪steps v (σ 2), steps v (σ 3)⟫ ∧
        ⟪steps v (τ 2), steps v (τ 3)⟫ = ⟪steps v (σ 0), steps v (σ 1)⟫) := by
  have h := (stepGram hv σ).pairs_eq hσ.1 hσ.2 (τ.trans σ.symm)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h hτ.1 hτ.2

/-- A weak singleton excludes every weak complementary pair. -/
private theorem weakSingleton_not_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ τ : Equiv.Perm Face} (hσ : WeakSingleton v σ) (hτ : WeakPair v τ) : False := by
  have hx : ∀ i : Fin 3, ⟪steps v (σ i.succ), steps v (σ i.succ)⟫ +
      ⟪steps v (σ 0), steps v (σ i.succ)⟫ ≤ 0 := by
    intro i
    rw [real_inner_self_eq_norm_sq]
    exact hσ i
  have h := (stepGram hv σ).not_apex_pair (hx 0) (hx 1) (hx 2) (τ.trans σ.symm)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h hτ.1 hτ.2

/-- The square of the apex step dominates the sum of the other three squares. -/
private theorem weakSingleton_norm {v : Face → Point} {σ : Equiv.Perm Face}
    (hσ : WeakSingleton v σ) :
    ‖steps v (σ 1)‖ ^ 2 + ‖steps v (σ 2)‖ ^ 2 + ‖steps v (σ 3)‖ ^ 2 ≤ ‖steps v (σ 0)‖ ^ 2 := by
  have h1 : ‖steps v (σ 1)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 1)⟫ ≤ 0 := hσ 0
  have h2 : ‖steps v (σ 2)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 2)⟫ ≤ 0 := hσ 1
  have h3 : ‖steps v (σ 3)‖ ^ 2 + ⟪steps v (σ 0), steps v (σ 3)⟫ ≤ 0 := hσ 2
  have hb := congrArg (fun z => ⟪steps v (σ 0), z⟫) (relabel_balance v σ)
  simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at hb
  linarith

/-- The total of the squared steps does not depend on the labeling. -/
private theorem steps_sq_total (v : Face → Point) (σ : Equiv.Perm Face) :
    ‖steps v (σ 0)‖ ^ 2 + ‖steps v (σ 1)‖ ^ 2 + ‖steps v (σ 2)‖ ^ 2 + ‖steps v (σ 3)‖ ^ 2 =
      ∑ i, ‖steps v i‖ ^ 2 := by
  rw [← Equiv.sum_comp σ (fun i => ‖steps v i‖ ^ 2), Fin.sum_univ_four]

/-- Two weak singleton geometries have the same apex. -/
private theorem weakSingleton_apex {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ τ : Equiv.Perm Face} (hσ : WeakSingleton v σ) (hτ : WeakSingleton v τ) :
    σ 0 = τ 0 := by
  by_contra hne
  have hpos : ∀ i, 0 < ‖steps v i‖ ^ 2 := by
    intro i
    have h := (stepGram hv (Equiv.refl Face)).pos i
    rwa [Equiv.refl_apply, real_inner_self_eq_norm_sq] at h
  have hs := weakSingleton_norm hσ
  have ht := weakSingleton_norm hτ
  have es := steps_sq_total v σ
  have et := steps_sq_total v τ
  obtain ⟨c, hc⟩ : ∃ c : Face, c ≠ σ 0 ∧ c ≠ τ 0 := by
    generalize σ 0 = a
    generalize τ 0 = b
    revert a b
    decide
  have hsub : ∑ i ∈ ({σ 0, τ 0, c} : Finset Face), ‖steps v i‖ ^ 2 ≤ ∑ i, ‖steps v i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  rw [Finset.sum_insert (by simp [hne, hc.1.symm]), Finset.sum_insert (by simp [hc.2.symm]),
    Finset.sum_singleton] at hsub
  have := hpos c
  linarith

/-- A strict singleton and a singleton with a vanishing excess do not coexist. -/
private theorem singleton_excess_ne {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ τ : Equiv.Perm Face}
    (hσ : ∀ i : Fin 3, excess (steps v (σ 0)) (steps v (σ i.succ)) < 0)
    (hτ : WeakSingleton v τ) (i : Fin 3) :
    excess (steps v (τ 0)) (steps v (τ i.succ)) ≠ 0 := by
  have hap := weakSingleton_apex hv (fun i => (hσ i).le) hτ
  have hne : σ.symm (τ i.succ) ≠ 0 := by
    intro h
    have h' : τ i.succ = τ 0 := by rw [← hap, ← h, Equiv.apply_symm_apply]
    exact Fin.succ_ne_zero i (τ.injective h')
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
  have h := hσ j
  rw [hj, Equiv.apply_symm_apply, hap] at h
  exact h.ne

/-- Two weak halves of the three rows meet. -/
private theorem rows_meet (π ρ : Equiv.Perm (Fin 3)) :
    ∃ i j : Fin 3, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ π i = ρ j := by
  have h1 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h2 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
  have key : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide
  rcases key _ _ _ _ h1 h2 with h | h | h | h
  · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, h⟩
  · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, h⟩
  · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, h⟩
  · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, h⟩

/-- A proper triangle is not a weak complementary-pair geometry. -/
private theorem properTriangle_not_pair {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hT : ProperTriangle v) {σ : Equiv.Perm Face} (hσ : WeakPair v σ) : False := by
  obtain ⟨π, hπ⟩ := properTriangle_canonical hv hT
  have hbal : steps v (σ 0) + steps v (σ 1) = -steps v (σ 2) + -steps v (σ 3) := by
    have h := relabel_balance v σ
    rw [← sub_eq_zero]
    rw [← h]
    abel
  obtain ⟨ρ, hρ⟩ := pair_canonical_of_guards hv σ (steps v ∘ σ) rfl
    ((midpoint_inner_le_iff _ _).mpr (by
      rw [add_sub_cancel_left]
      exact hσ.1))
    ((midpoint_inner_le_iff _ _).mpr (by
      change 0 ≤ ⟪-steps v (σ 2), steps v (σ 0) + steps v (σ 1) - -steps v (σ 2)⟫
      rw [hbal, add_sub_cancel_left, inner_neg_neg]
      exact hσ.2))
  obtain ⟨i, j, hi, hj, he⟩ := rows_meet π ρ
  have h3 : posCount (certificate v (π i)) = 3 := by
    rcases hi with rfl | rfl
    · exact hπ.1.2
    · exact hπ.2.2
  have h2 : posCount (certificate v (ρ j)) = 2 := by
    rcases hj with rfl | rfl
    · exact hρ.1.2
    · exact hρ.2.2
  rw [he, h2] at h3
  exact absurd h3 (by decide)

/-- A proper triangle is not a weak singleton geometry. -/
private theorem properTriangle_not_singleton {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hT : ProperTriangle v) {σ : Equiv.Perm Face} (hσ : WeakSingleton v σ) : False := by
  obtain ⟨π, hπ⟩ := properTriangle_canonical hv hT
  obtain ⟨ρ, hρ⟩ := singleton_canonical_of_guards hv σ (steps v ∘ σ) rfl hσ
  have h2 := (hρ (ρ.symm (π 0))).2
  rw [Equiv.apply_symm_apply, hπ.1.2] at h2
  exact absurd h2 (by decide)

/-- Every tetrahedron without a four-contact maximizing sphere has one of the five geometries. -/
theorem exists_lowContactLabel {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) : ∃ l : LowContactLabel, l.Holds v := by
  obtain ⟨k, hk⟩ := winners_nonempty v
  have hle := posCount_le_contactCount v k
  have hinj : Function.Injective (points v k) :=
    (chart_indep_rows v hv (Equiv.refl Face) k).injective
  have hge := two_le_posCount hinj (certificate v k)
  have hc := winner_contact_two_or_three hv hn hk
  have hp : posCount (certificate v k) = 2 ∨ posCount (certificate v k) = 3 := by omega
  rcases hp with hp | hp
  · rcases diameter_cases_of_twoSupport hv hn hk hp with h | h | h | h
    · exact ⟨.pairDiameter, h⟩
    · exact ⟨.singletonDiameter, h⟩
    · exact ⟨.singletonOneContact, h⟩
    · exact ⟨.pairOneZero, h⟩
  · exact ⟨.properTriangle, properTriangle_of_threeSupport hv hn hk hp⟩

/-- A strict complementary pair excludes a complementary pair with a vanishing dot. -/
private theorem pair_not_oneZero {v : Face → Point} (hv : AffineIndependent ℝ v)
    (h : PairDiameter v) (h' : PairOneZero v) : False := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h' | h'⟩ := h'
  · rcases weakPair_dots hv (σ := σ) (τ := τ) ⟨h1.le, h2.le⟩ ⟨h'.1.ge, h'.2.le⟩ with e | e
    · exact h1.ne (h'.1.symm.trans e.1)
    · exact h2.ne (h'.1.symm.trans e.1)
  · rcases weakPair_dots hv (σ := σ) (τ := τ) ⟨h1.le, h2.le⟩ ⟨h'.1.le, h'.2.ge⟩ with e | e
    · exact h2.ne (h'.2.symm.trans e.2)
    · exact h1.ne (h'.2.symm.trans e.2)

/-- Both complementary-pair geometries give the weak form. -/
private theorem PairDiameter.weak {v : Face → Point} (h : PairDiameter v) :
    ∃ σ, WeakPair v σ :=
  let ⟨σ, h1, h2⟩ := h
  ⟨σ, h1.le, h2.le⟩

/-- A complementary pair with one vanishing dot gives the weak form. -/
private theorem PairOneZero.weak {v : Face → Point} (h : PairOneZero v) :
    ∃ σ, WeakPair v σ := by
  obtain ⟨σ, h | h⟩ := h
  · exact ⟨σ, h.1.ge, h.2.le⟩
  · exact ⟨σ, h.1.le, h.2.ge⟩

/-- The five low-contact geometries are mutually exclusive. -/
theorem lowContactLabel_unique {v : Face → Point} (hv : AffineIndependent ℝ v)
    {l m : LowContactLabel} (hl : l.Holds v) (hm : m.Holds v) : l = m := by
  have pt : PairDiameter v → ProperTriangle v → False := fun h t =>
    let ⟨_, h⟩ := h.weak
    properTriangle_not_pair hv t h
  have zt : PairOneZero v → ProperTriangle v → False := fun h t =>
    let ⟨_, h⟩ := h.weak
    properTriangle_not_pair hv t h
  have st : SingletonDiameter v → ProperTriangle v → False := fun ⟨_, h⟩ t =>
    properTriangle_not_singleton hv t fun i => (h i).le
  have ot : SingletonOneContact v → ProperTriangle v → False := fun ⟨_, h, _⟩ t =>
    properTriangle_not_singleton hv t h
  have ps : PairDiameter v → SingletonDiameter v → False := fun h ⟨_, s⟩ =>
    let ⟨_, h⟩ := h.weak
    weakSingleton_not_pair hv (fun i => (s i).le) h
  have po : PairDiameter v → SingletonOneContact v → False := fun h ⟨_, s, _⟩ =>
    let ⟨_, h⟩ := h.weak
    weakSingleton_not_pair hv s h
  have zs : PairOneZero v → SingletonDiameter v → False := fun h ⟨_, s⟩ =>
    let ⟨_, h⟩ := h.weak
    weakSingleton_not_pair hv (fun i => (s i).le) h
  have zo : PairOneZero v → SingletonOneContact v → False := fun h ⟨_, s, _⟩ =>
    let ⟨_, h⟩ := h.weak
    weakSingleton_not_pair hv s h
  have so : SingletonDiameter v → SingletonOneContact v → False := fun ⟨_, s⟩ ⟨_, o, i, hi, _⟩ =>
    singleton_excess_ne hv s o i hi
  have pz := pair_not_oneZero hv
  cases l <;> cases m <;> first
    | rfl
    | exact (pt hl hm).elim
    | exact (pt hm hl).elim
    | exact (zt hl hm).elim
    | exact (zt hm hl).elim
    | exact (st hl hm).elim
    | exact (st hm hl).elim
    | exact (ot hl hm).elim
    | exact (ot hm hl).elim
    | exact (ps hl hm).elim
    | exact (ps hm hl).elim
    | exact (po hl hm).elim
    | exact (po hm hl).elim
    | exact (zs hl hm).elim
    | exact (zs hm hl).elim
    | exact (zo hl hm).elim
    | exact (zo hm hl).elim
    | exact (so hl hm).elim
    | exact (so hm hl).elim
    | exact (pz hl hm).elim
    | exact (pz hm hl).elim

/-- A nondegenerate tetrahedron without a four-contact maximizing sphere has exactly one of the
five low-contact geometries. -/
theorem existsUnique_lowContactLabel {v : Face → Point} (hv : AffineIndependent ℝ v)
    (hn : ¬ FourOn v) : ∃! l : LowContactLabel, l.Holds v := by
  obtain ⟨l, hl⟩ := exists_lowContactLabel hv hn
  exact ⟨l, hl, fun _ hm => lowContactLabel_unique hv hm hl⟩

end HearingTetrahedra.ContactTypes
