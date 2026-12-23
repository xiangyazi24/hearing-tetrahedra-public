import HearingTetrahedra.LowContactFormula.ConfigBox
import HearingTetrahedra.BridgeGerm.MomentExpansion

/-!
# One cyclic order as a sum over its short gaps

If every gap of weight zero has positive slack, the sum over one cyclic order is a
sum over the short gaps of weight zero, with exponential weights, of the series of
the configurations.  All other gaps run over a full lattice.
-/

noncomputable section

open Finset MeasureTheory Module Filter
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)} {r d : ℕ}

/-- The good gap vectors, grouped by their truncated gaps, carry the sum over one order. -/
theorem exists_goodFibre_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) (J : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m ≥ m₀, ∀ N, InBlock J m N →
      |mesh N ^ n * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g -
        ∑ c ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (m ^ 2 + 2),
          mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g| ≤
        C * mesh N ^ (J + 1) := by
  classical
  obtain ⟨C, hC, h2⟩ := exists_gapTerm_le ha
  obtain ⟨c, hc, h3⟩ := exists_not_good_le ha hb B k
  obtain ⟨C', hC', h4⟩ := exists_small_sum a J hC hc
  obtain ⟨m₂, h5⟩ := exists_isLarge B J
  refine ⟨C', max 2 m₂, hC', fun m hm N hN => ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hL := h5 m ((le_max_right _ _).trans hm) N hN
  let T : Finset (Fin (n + 1) → ℕ) := Fintype.piFinset fun _ => range (m ^ 2 + 2)
  have hgood : ∑ c ∈ T, mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g =
      mesh N ^ n * ∑ g ∈ (gapSet σ N).filter (IsGood B k m N), gapTerm a σ B.radius m N g := by
    rw [← mul_sum]
    congr 1
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := (gapSet σ N).filter (IsGood B k m N))
      (g := truncate (m ^ 2)) (t := T) (fun g _ => Fintype.mem_piFinset.mpr fun l =>
        mem_range.mpr (by rw [truncate]; omega)) fun g => gapTerm a σ B.radius m N g)
    refine sum_congr rfl fun c _ => sum_congr ?_ fun _ _ => rfl
    ext g
    simp [goodFibre, and_assoc]
  change |_ - ∑ c ∈ T, _| ≤ _
  rw [hgood, ← sum_filter_add_sum_filter_not (gapSet σ N) (IsGood B k m N), mul_add,
    add_sub_cancel_left]
  refine h4 σ B.radius m N _ hN (filter_subset _ _) fun g hg => ?_
  obtain ⟨hg1, hg2⟩ := mem_filter.mp hg
  refine (h2 σ B k B.radius m N hL.pos g hg1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [sub_self, mul_zero, zero_sub, Real.exp_le_exp, neg_le_neg_iff]
  exact h3 m N hm2 hL g hg2

/-- The configurations: arbitrary short gaps of weight zero, long gaps elsewhere. -/
def configs (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) :
    Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun l => if B.weight l = 0 then range (m ^ 2 + 1) else
    {m ^ 2 + 1}).filter (Admissible σ)

omit [FiniteDimensional ℝ V] in
theorem mem_configs {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {m : ℕ}
    {c : Fin (n + 1) → ℕ} : c ∈ configs B m ↔ Admissible σ c ∧
      ∀ l, (B.weight l = 0 ∧ c l ≤ m ^ 2) ∨ (0 < B.weight l ∧ c l = m ^ 2 + 1) := by
  classical
  rw [configs, mem_filter, Fintype.mem_piFinset, and_comm]
  refine and_congr_right fun _ => forall_congr' fun l => ?_
  by_cases h : B.weight l = 0
  · rw [if_pos h, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => (h'.resolve_right fun h'' => h''.1.ne' h).2⟩
  · rw [if_neg h, mem_singleton]
    exact ⟨fun h' => Or.inr ⟨B.weight_pos h, h'⟩, fun h' => (h'.resolve_left fun h'' => h h''.1).2⟩

/-- An enumeration of the free gaps of an order, with a law for the lattice of their directions
and with the transverse directions. -/
structure FreeFrame (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (d : ℕ) (e : Fin r → V) (κ C c b₀ : ℝ) where
  /-- The free gaps. -/
  gap : Fin d ≃ {l : Fin (n + 1) // l ≠ k ∧ 0 < B.weight l}
  /-- The number of gaps. -/
  dim : n = d + r
  /-- The dimension of the space. -/
  finrank_eq : finrank ℝ V = d + r
  /-- The sums over the lattice of the free gaps. -/
  law : LatticeLaw (fun h : Fin d → ℤ => ∑ i, (h i : ℝ) • cutDirection a σ k (gap i)) e d κ C c b₀
  /-- The free directions have no transverse component. -/
  perp : ∀ i c, ⟪e c, cutDirection a σ k (gap i)⟫ = 0

/-- The places of a configuration. -/
def configPlaces (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) (m : ℕ) (c : Fin (n + 1) → ℕ) :
    Fin (n + 1) → ℕ := place σ k (m ^ 2) c

/-- The series of one order over a family of configurations. -/
def orderSeries (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (e : Fin r → V) (G : ℕ → Finset (Fin (n + 1) → ℕ)) (m : ℕ) (t : ℂ) : ℂ :=
  ∑ c ∈ G m, (Real.exp (-∑ l, c l * B.slack l) : ℂ) *
    configSeries e (m ^ 2) (shortLength n (m ^ 2)) a (configPlaces σ k m c) (cutDrift B k)
      (configShift B k c) t

/-- The series depends only on the transverse part of the displacement. -/
theorem configSeries_congr {I : Type*} [Fintype I] (e : Fin r → V) (K P : ℕ) (a : I → V)
    (S : I → ℕ) (θ : V) {q q' : V} (h : transverse e q = transverse e q') :
    configSeries e K P a S θ q = configSeries e K P a S θ q' := by
  have h1 : transverseSq (V := V) e P q = transverseSq e P q' := by
    funext ω
    rw [transverseSq, transverseSq, transverse_sub, transverse_sub, h]
  rw [configSeries, configSeries, h1]

omit [FiniteDimensional ℝ V] in
/-- The number of configurations is moderate. -/
theorem card_configs_le (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (m : ℕ) :
    (#(configs B m) : ℝ) ≤ ((m : ℝ) ^ 2 + 1) ^ (n + 1) := by
  classical
  have h1 : #(configs B m) ≤ (m ^ 2 + 1) ^ (n + 1) := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ (m ^ 2 + 1) fun l _ => ?_).trans (le_of_eq (by simp))
    split_ifs
    · rw [card_range]
    · rw [card_singleton]
      omega
  exact_mod_cast h1

/-- A family of configurations with truncated gaps. -/
def Truncated (G : ℕ → Finset (Fin (n + 1) → ℕ)) : Prop := ∀ m, ∀ c ∈ G m, ∀ l, c l ≤ m ^ 2 + 1

omit [FiniteDimensional ℝ V] in
theorem truncated_configs (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) :
    Truncated (configs B) := fun m c hc l => by
  rcases (mem_configs.mp hc).2 l with h | h <;> omega

/-- The number of truncated configurations is moderate. -/
theorem Truncated.card_le {G : ℕ → Finset (Fin (n + 1) → ℕ)} (hG : Truncated G) (m : ℕ) :
    (#(G m) : ℝ) ≤ ((m : ℝ) ^ 2 + 2) ^ (n + 1) := by
  classical
  have h1 : G m ⊆ Fintype.piFinset fun _ => range (m ^ 2 + 2) := fun c hc =>
    Fintype.mem_piFinset.mpr fun l => mem_range.mpr (by have := hG m c hc l; omega)
  have h2 := card_le_card h1
  rw [Fintype.card_piFinset] at h2
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h2
  exact_mod_cast h2

omit [FiniteDimensional ℝ V] in
/-- The displacement of a configuration is moderate. -/
theorem exists_configShift_le (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
    (k : Fin (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) (c : Fin (n + 1) → ℕ),
      (∀ l, c l ≤ m ^ 2 + 1) → ‖configShift B k c‖ ≤ D * ((m : ℝ) ^ 2 + 1) := by
  refine ⟨∑ l, ‖cutDirection a σ k l‖, sum_nonneg fun _ _ => norm_nonneg _, fun m c hc => ?_⟩
  rw [configShift, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  split_ifs with h
  · rw [norm_smul, Real.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc l) (norm_nonneg _)
  · rw [norm_zero]
    positivity

end HearingTetrahedra.LowContactFormula
