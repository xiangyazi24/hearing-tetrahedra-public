import HearingTetrahedra.FourContactZero.FullContact

/-!
# Maximizers of the rate with a fixed first place

The first label is placed at a point of the circle such that no maximizer puts another label at the point
where the circle is cut.  Then there are finitely many maximizers, all inside the open interval.  Near each
of them the rate is an exact quadratic form, and away from all of them the rate has a linear loss.
-/

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace HearingTetrahedra.FourContactZero

open BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The properties of a finite set of maximizers with the first label at `α`, with a common distance `ε`. -/
structure IsMaximizerSet (a : Fin (n + 1) → V) (R α ε : ℝ) (F : Finset (Fin n → ℝ)) : Prop where
  /-- The distance is positive. -/
  pos : 0 < ε
  /-- The first place is inside the interval. -/
  anchor : 2 * ε ≤ α ∧ α ≤ 1 - 2 * ε
  /-- All places are inside the interval. -/
  inside : ∀ ρ ∈ F, ∀ j, 2 * ε ≤ ρ j ∧ ρ j ≤ 1 - 2 * ε
  /-- Different places are separated. -/
  separated : ∀ ρ ∈ F, ∀ i j, (Fin.cons α ρ : Fin (n + 1) → ℝ) i < (Fin.cons α ρ : Fin (n + 1) → ℝ) j →
    (Fin.cons α ρ : Fin (n + 1) → ℝ) i + 4 * ε ≤ (Fin.cons α ρ : Fin (n + 1) → ℝ) j
  /-- Coincident labels have orthogonal directions. -/
  orthogonal : ∀ ρ ∈ F, ∀ i j, i ≠ j →
    (Fin.cons α ρ : Fin (n + 1) → ℝ) i = (Fin.cons α ρ : Fin (n + 1) → ℝ) j → ⟪a i, a j⟫ = 0
  /-- Different maximizers are separated. -/
  distinct : ∀ ρ ∈ F, ∀ ρ' ∈ F, (∀ j, |ρ j - ρ' j| ≤ 2 * ε) → ρ = ρ'
  /-- The rate is a quadratic form near a maximizer. -/
  quadratic : ∀ ρ ∈ F, ∀ x : Fin (n + 1) → ℝ, (∀ i, |x i| ≤ ε) →
    circleRate a (fun i => (Fin.cons α ρ : Fin (n + 1) → ℝ) i + x i) = R ^ 2 - ‖∑ i, x i • a i‖ ^ 2
  /-- The rate has a loss away from the maximizers. -/
  far : ∃ η : ℝ, 0 < η ∧ ∀ ρ : Fin n → ℝ, (∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ ρ' ∈ F, ∃ j, ε < |ρ j - ρ' j|) → circleRate a (Fin.cons α ρ) ≤ R ^ 2 - η

/-- A finite family of positive numbers has a positive lower bound. -/
theorem eventually_le_of_finite {ι : Type*} [Finite ι] {p : ι → Prop} {r : ι → ℝ}
    (h : ∀ i, p i → 0 < r i) (c : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, p i → c * ε ≤ r i := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : p i
  · have h1 : Continuous fun ε : ℝ => c * ε := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [mul_zero] at h2
    exact (h2.eventually_le_const (h i hi)).mono fun ε hε _ => hε
  · exact Eventually.of_forall fun ε h' => absurd h' hi

variable [FiniteDimensional ℝ V] {a : Fin (n + 1) → V}

/-- **A good place for the first label.** -/
theorem exists_isMaximizerSet (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : ∀ σ : Equiv.Perm (Fin n), EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {R : ℝ}
    (hR : ∀ σ, (B σ).radius ≤ R) (horth : OrthogonalContacts a R) :
    ∃ (α ε : ℝ) (F : Finset (Fin n → ℝ)), IsMaximizerSet a R α ε F := by
  classical
  obtain ⟨α, hα, hαB⟩ : ∃ α ∈ Set.Ioo (0 : ℝ) 1, α ∉
      Set.range fun p : Equiv.Perm (Fin n) × Fin n => 1 - optimum (B p.1) p.2 :=
    ((Set.Ioo_infinite one_pos).sdiff (Set.finite_range _)).nonempty.imp fun _ h => ⟨h.1, h.2⟩
  let P : (Fin n → ℝ) → Prop := fun ρ => (∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1) ∧
    circleRate a (Fin.cons α ρ) = R ^ 2
  -- the places after a turn that moves the first label to zero
  have hturn (ρ) (hρ : P ρ) : circleRate a (Fin.cons 0 fun j => Int.fract (ρ j - α)) = R ^ 2 := by
    rw [← hρ.2, ← circleRate_fract a (τ := Fin.cons α ρ) (fun i => ?_) (-α)]
    · congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [sub_eq_add_neg]
    · exact Fin.cases ⟨hα.1.le, hα.2.le⟩ (fun j => by simpa using hρ.1 j) i
  have hfr (ρ : Fin n → ℝ) (j) : Int.fract (ρ j - α) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hopt (ρ) (hρ : P ρ) : ∃ σ, (fun j => Int.fract (ρ j - α)) = optimum (B σ) :=
    ⟨_, (eq_optimum_of_circleRate_eq ha hb (B _) (hR _)
      (Tuple.monotone_sort fun j => Int.fract (ρ j - α))
        (fun j => ⟨(hfr ρ j).1, (hfr ρ j).2.le⟩) (hturn ρ hρ)).2⟩
  have hback (ρ : Fin n → ℝ) (j) : Int.fract (Int.fract (ρ j - α) + α) = Int.fract (ρ j) := by
    rw [Int.fract_eq_fract]
    exact ⟨-⌊ρ j - α⌋, by rw [Int.fract]; push_cast; ring⟩
  have hin (ρ) (hρ : P ρ) (j) : ρ j ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨σ, hσ⟩ := hopt ρ hρ
    have h1 : Int.fract (ρ j) ≠ 0 := by
      intro h
      rw [← hback, Int.fract_eq_iff] at h
      obtain ⟨-, -, z, hz⟩ := h
      have h2 := hfr ρ j
      have h3 : (z : ℝ) = 1 := by
        have h4 : (0 : ℝ) < z := by linarith [h2.1, hα.1]
        have h5 : (z : ℝ) < 2 := by linarith [h2.2, hα.2]
        have h6 : 0 < z := by exact_mod_cast h4
        have h7 : z < 2 := by exact_mod_cast h5
        exact_mod_cast (by omega : z = 1)
      refine hαB ⟨(σ, j), ?_⟩
      have h8 := congrFun hσ j
      beta_reduce at h8 ⊢
      rw [← h8]
      linarith
    have h2 := hρ.1 j
    refine ⟨lt_of_le_of_ne h2.1 fun h => h1 ?_, lt_of_le_of_ne h2.2 fun h => h1 ?_⟩
    · rw [← h, Int.fract_zero]
    · rw [h, Int.fract_one]
  have hfin : {ρ | P ρ}.Finite := by
    refine (Set.finite_range fun (σ : Equiv.Perm (Fin n)) (j : Fin n) =>
      Int.fract (optimum (B σ) j + α)).subset fun ρ hρ => ?_
    obtain ⟨σ, hσ⟩ := hopt ρ hρ
    refine ⟨σ, funext fun j => ?_⟩
    have h1 := hin ρ hρ j
    change Int.fract (optimum (B σ) j + α) = ρ j
    rw [← congrFun hσ j, hback, Int.fract_eq_self.mpr ⟨h1.1.le, h1.2⟩]
  let F := hfin.toFinset
  have hF (ρ) : ρ ∈ F ↔ P ρ := hfin.mem_toFinset
  have hinside (ρ : F) (i : Fin (n + 1)) : (Fin.cons α ρ.1 : Fin (n + 1) → ℝ) i ∈ Set.Ioo (0 : ℝ) 1 :=
    Fin.cases hα (fun j => by simpa using hin ρ.1 ((hF _).mp ρ.2) j) i
  have horth' (ρ : F) (i j) (hij : i ≠ j)
      (h : (Fin.cons α ρ.1 : Fin (n + 1) → ℝ) i = (Fin.cons α ρ.1 : Fin (n + 1) → ℝ) j) :
      ⟪a i, a j⟫ = 0 := by
    have hρ := (hF _).mp ρ.2
    refine horth _ (hfr ρ.1) (hturn ρ.1 hρ) i j hij ?_
    have h1 (i : Fin (n + 1)) : (Fin.cons 0 (fun j => Int.fract (ρ.1 j - α)) : Fin (n + 1) → ℝ) i =
        Int.fract ((Fin.cons α ρ.1 : Fin (n + 1) → ℝ) i - α) := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h1, h1, h]
  have hle (τ : Fin (n + 1) → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) : circleRate a τ ≤ R ^ 2 :=
    circleRate_le ha B hR hτ
  choose δ hδ hquad using fun ρ : F => exists_quadratic_neighborhood ha hle (hinside ρ)
    ((hF _).mp ρ.2).2 (horth' ρ)
  have e1 := eventually_le_of_finite (p := fun _ : F => True) (r := δ) (fun ρ _ => hδ ρ) 1
  have e2 := eventually_le_of_finite (p := fun _ : F × Fin (n + 1) => True)
    (r := fun p => (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2) (fun p _ => (hinside p.1 p.2).1) 2
  have e3 := eventually_le_of_finite (p := fun _ : F × Fin (n + 1) => True)
    (r := fun p => 1 - (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2)
      (fun p _ => sub_pos.mpr (hinside p.1 p.2).2) 2
  have e4 := eventually_le_of_finite (p := fun p : F × Fin (n + 1) × Fin (n + 1) =>
      (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2.1 < (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2.2)
    (r := fun p => (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2.2 -
      (Fin.cons α p.1.1 : Fin (n + 1) → ℝ) p.2.1) (fun p hp => sub_pos.mpr hp) 4
  have e5 := eventually_le_of_finite (p := fun p : F × F => p.1 ≠ p.2)
    (r := fun p => ‖p.1.1 - p.2.1‖)
      (fun p hp => norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hp (Subtype.ext h))) 3
  have e6 := eventually_le_of_finite (p := fun _ : Unit => True) (r := fun _ => min α (1 - α))
    (fun _ _ => lt_min hα.1 (sub_pos.mpr hα.2)) 2
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h0, h1, h2, h3, h4, h5, h6⟩ :=
    (e0.and (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))).exists
  have h6' := le_min_iff.mp (h6 () trivial)
  refine ⟨α, ε, F, h0, ⟨h6'.1, by linarith [h6'.2]⟩, fun ρ hρ j => ?_, fun ρ hρ i j hij => ?_,
    fun ρ hρ => horth' ⟨ρ, hρ⟩, fun ρ hρ ρ' hρ' h => ?_, fun ρ hρ x hx => ?_, ?_⟩
  · have h7 := h2 (⟨ρ, hρ⟩, j.succ) trivial
    have h8 := h3 (⟨ρ, hρ⟩, j.succ) trivial
    simp only [Fin.cons_succ] at h7 h8
    exact ⟨h7, by linarith⟩
  · have h7 := h4 (⟨ρ, hρ⟩, i, j) hij
    beta_reduce at h7
    linarith
  · by_contra hne
    have h7 := h5 (⟨ρ, hρ⟩, ⟨ρ', hρ'⟩) fun h => hne (congrArg Subtype.val h)
    have h8 : ‖ρ - ρ'‖ ≤ 2 * ε := (pi_norm_le_iff_of_nonneg (by positivity)).mpr h
    beta_reduce at h7
    linarith
  · refine hquad ⟨ρ, hρ⟩ x fun i => (hx i).trans ?_
    have := h1 ⟨ρ, hρ⟩ trivial
    linarith
  · let K : Set (Fin n → ℝ) := Set.Icc 0 1 ∩ {ρ | ∀ ρ' ∈ F, ∃ j, ε ≤ |ρ j - ρ' j|}
    have hclosed : IsClosed {ρ : Fin n → ℝ | ∀ ρ' ∈ F, ∃ j, ε ≤ |ρ j - ρ' j|} := by
      have h7 : {ρ : Fin n → ℝ | ∀ ρ' ∈ F, ∃ j, ε ≤ |ρ j - ρ' j|} =
          ⋂ ρ' ∈ F, ⋃ j, {ρ | ε ≤ |ρ j - ρ' j|} := by
        ext ρ
        simp
      rw [h7]
      exact isClosed_biInter fun ρ' _ => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const (by fun_prop)
    have hK : IsCompact K := isCompact_Icc.inter_right hclosed
    have hcont : Continuous fun ρ : Fin n → ℝ => circleRate a (Fin.cons α ρ) :=
      (continuous_circleRate a).comp (continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_const
        · simpa using continuous_apply j)
    have hmem (ρ : Fin n → ℝ) (h7 : ∀ j, ρ j ∈ Set.Icc (0 : ℝ) 1)
        (h8 : ∀ ρ' ∈ F, ∃ j, ε < |ρ j - ρ' j|) : ρ ∈ K :=
      ⟨⟨fun j => (h7 j).1, fun j => (h7 j).2⟩, fun ρ' h9 => (h8 ρ' h9).imp fun _ => le_of_lt⟩
    rcases K.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun ρ h7 h8 => absurd (hempty ▸ hmem ρ h7 h8) (Set.notMem_empty ρ)⟩
    obtain ⟨ρ₀, hρ₀, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    have h7 (j) : ρ₀ j ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₀.1.1 j, hρ₀.1.2 j⟩
    have h8 : circleRate a (Fin.cons α ρ₀) < R ^ 2 := by
      refine lt_of_le_of_ne (hle _ fun i => Fin.cases ⟨hα.1.le, hα.2.le⟩
        (fun j => by simpa using h7 j) i) fun h => ?_
      obtain ⟨j, hj⟩ := hρ₀.2 ρ₀ ((hF _).mpr ⟨h7, h⟩)
      rw [sub_self, abs_zero] at hj
      exact absurd hj (not_le.mpr h0)
    refine ⟨R ^ 2 - circleRate a (Fin.cons α ρ₀), sub_pos.mpr h8, fun ρ h9 h10 => ?_⟩
    rw [sub_sub_cancel]
    exact hmax (hmem ρ h9 h10)

end HearingTetrahedra.FourContactZero
