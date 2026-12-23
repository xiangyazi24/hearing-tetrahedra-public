import HearingTetrahedra.LowContactFormula.BlockPole
import HearingTetrahedra.LowContactFormula.PairBlocks
import HearingTetrahedra.LowContactFormula.SingleLimit

/-!
# Relabelling of blocks

The density of a block does not depend on the names of its labels and on the label which carries the
origin.  For one label and for two labels it is explicit.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm GermFormula.BlockAmplitude

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {I J : Type*} [Fintype I] [Fintype J]

omit [FiniteDimensional ℝ V] [Fintype I] [Fintype J] in
/-- The exponent of a set of labels is invariant under a change of names. -/
theorem subsetExponent_comp (e : J ≃ I) (b : I → V) (w : V) (T : Finset J) :
    subsetExponent (fun j => b (e j)) w T = subsetExponent b w (T.map e.toEmbedding) := by
  simp only [subsetExponent, sum_map, Equiv.coe_toEmbedding]

omit [FiniteDimensional ℝ V] in
/-- Strictness of the drift is invariant under a change of names. -/
theorem IsStrict.comp {b : I → V} {w : V} (hs : IsStrict b w) (e : J ≃ I) :
    IsStrict (fun j => b (e j)) w := fun T h1 h2 => by
  rw [subsetExponent_comp]
  refine hs _ (h1.map) fun h => h2 ?_
  rw [← map_univ_equiv e] at h
  exact map_injective _ h

/-- The term of a relative placement is invariant under a change of names. -/
theorem blockTerm_comp (e : J ≃ I) (K : ℕ) (b : I → V) (w : V) (g : I → ℤ) :
    blockTerm K (fun j => b (e j)) w (fun j => g (e j)) = blockTerm K b w g := by
  have h1 : anchors K (fun j => g (e j)) = fun j => anchors K g (e j) := by
    funext j
    have h2 : (anchors K (fun j => g (e j)) j : ℤ) = anchors K g (e j) := by
      rw [anchors_cast, anchors_cast, e.sum_comp fun i => |g i|]
    exact_mod_cast h2
  rw [blockTerm_eq_toReal, blockTerm_eq_toReal, h1, placedMoment_comp]

/-- The term depends only on the differences of the places. -/
theorem blockTerm_sub {b : I → V} {w : V} (hcrit : subsetExponent b w univ = 0) (K : ℕ)
    (g : I → ℤ) (n : ℤ) : blockTerm K b w (fun i => g i - n) = blockTerm K b w g := by
  rw [blockTerm_eq_toReal, blockTerm_eq_toReal]
  congr 1
  refine placedMoment_congr hcrit (le_anchors _ _) (le_anchors _ _) fun i j => ?_
  simp only [anchors_cast]
  ring

/-- The change of names and of the origin. -/
def pinnedEquiv (e : J ≃ I) (p : J) (q : I) : Pinned p ≃ Pinned q where
  toFun g := ⟨fun i => g.1 (e.symm i) - g.1 (e.symm q), sub_self _⟩
  invFun g := ⟨fun j => g.1 (e j) - g.1 (e p), sub_self _⟩
  left_inv g := Subtype.ext (funext fun j => by
    change g.1 (e.symm (e j)) - g.1 (e.symm q) - (g.1 (e.symm (e p)) - g.1 (e.symm q)) = g.1 j
    rw [e.symm_apply_apply, e.symm_apply_apply, g.2]
    ring)
  right_inv g := Subtype.ext (funext fun i => by
    change g.1 (e (e.symm i)) - g.1 (e p) - (g.1 (e (e.symm q)) - g.1 (e p)) = g.1 i
    rw [e.apply_symm_apply, e.apply_symm_apply, g.2]
    ring)

/-- **The density does not depend on names.** -/
theorem blockDensity_comp [DecidableEq I] [DecidableEq J] (e : J ≃ I) (p : J) (q : I) {b : I → V}
    (hb : ∀ i, b i ≠ 0) {w : V} (hcrit : subsetExponent b w univ = 0) (hs : IsStrict b w) :
    blockDensity p (fun j => b (e j)) w = blockDensity q b w := by
  have hcrit' : subsetExponent (fun j => b (e j)) w univ = 0 := by
    rw [subsetExponent_comp, map_univ_equiv, hcrit]
  refine tendsto_nhds_unique (tendsto_blockSum p (fun j => hb (e j)) hcrit' (hs.comp e)).2
    ((tendsto_blockSum q hb hcrit hs).2.congr fun K => ?_)
  rw [← (pinnedEquiv e p q).tsum_eq]
  refine tsum_congr fun g => ?_
  change blockTerm K b w (fun i => g.1 (e.symm i) - g.1 (e.symm q)) = _
  rw [blockTerm_sub hcrit, ← blockTerm_comp e]
  congr 1
  funext j
  rw [e.symm_apply_apply]

/-- **The pole at the wall of an arbitrary group of labels.** -/
theorem exists_wall_series_of {I₁ I₂ : Type u} [Fintype I₁] [Fintype I₂] [DecidableEq I₁]
    [DecidableEq I₂] [DecidableEq I] (ε : I₁ ⊕ I₂ ≃ I) (p : I) (p₁ : I₁) (p₂ : I₂) {b : I → V}
    (hb : ∀ i, b i ≠ 0) (w : V) {e : Fin 2 → V} (he : Orthonormal ℝ e)
    (hcrit : ∀ x, subsetExponent b (w + frameShift e x) univ = 0) {J₀ : Finset I}
    (hJ₀ : (backSet I₁ I₂).map ε.toEmbedding = J₀) {x₀ : ℝ × ℝ}
    (hJ : ∀ T : Finset I, T.Nonempty → T ≠ univ → T ≠ J₀ →
      subsetExponent b (w + frameShift e x₀) T < 0)
    (h0 : subsetExponent b (w + frameShift e x₀) J₀ = 0) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x₀.1, x₀.2) ∧ ∀ᶠ x : ℝ × ℝ in 𝓝 x₀,
      (∀ T : Finset I, T.Nonempty → T ≠ univ → T ≠ J₀ →
        subsetExponent b (w + frameShift e x) T < 0) ∧
      (subsetExponent b (w + frameShift e x) J₀ < 0 → G (x.1, x.2) =
        (((1 - Real.exp (subsetExponent b (w + frameShift e x) J₀)) *
          blockDensity p b (w + frameShift e x) : ℝ) : ℂ)) ∧
      (subsetExponent b (w + frameShift e x) J₀ = 0 →
        ((subsetExponent (fun i => b (ε (.inl i)))
            (w + frameShift e x + ∑ j, b (ε (.inr j))) univ = 0 ∧
          IsStrict (fun i => b (ε (.inl i))) (w + frameShift e x + ∑ j, b (ε (.inr j)))) ∧
        (subsetExponent (fun j => b (ε (.inr j))) (w + frameShift e x) univ = 0 ∧
          IsStrict (fun j => b (ε (.inr j))) (w + frameShift e x))) ∧
        G (x.1, x.2) =
        ((blockDensity p₁ (fun i => b (ε (.inl i))) (w + frameShift e x + ∑ j, b (ε (.inr j))) *
          blockDensity p₂ (fun j => b (ε (.inr j))) (w + frameShift e x) : ℝ) : ℂ)) := by
  have hcrit' (x) : subsetExponent (fun j => b (ε j)) (w + frameShift e x) univ = 0 := by
    rw [subsetExponent_comp, map_univ_equiv, hcrit]
  have hback (x) : subsetExponent (fun j => b (ε j)) (w + frameShift e x) (backSet I₁ I₂) =
      subsetExponent b (w + frameShift e x) J₀ := by rw [subsetExponent_comp, hJ₀]
  have htrans {x : ℝ × ℝ} (hx : ∀ T : Finset I, T.Nonempty → T ≠ univ → T ≠ J₀ →
      subsetExponent b (w + frameShift e x) T < 0) (T : Finset (I₁ ⊕ I₂)) (h1 : T.Nonempty)
      (h2 : T ≠ univ) (h3 : T ≠ backSet I₁ I₂) :
      subsetExponent (fun j => b (ε j)) (w + frameShift e x) T < 0 := by
    rw [subsetExponent_comp]
    refine hx _ h1.map (fun h => h2 ?_) fun h => h3 ?_
    · rw [← map_univ_equiv ε] at h
      exact map_injective _ h
    · rw [← hJ₀] at h
      exact map_injective _ h
  obtain ⟨G, hG, h⟩ := exists_wall_series p₁ p₂ (b := fun j => b (ε j)) (fun j => hb _) w he hcrit'
    (x₀ := x₀) (htrans hJ) (by rw [hback, h0])
  refine ⟨G, hG, ?_⟩
  have hopen : ∀ᶠ x in 𝓝 x₀, ∀ T : Finset I, T.Nonempty → T ≠ univ → T ≠ J₀ →
      subsetExponent b (w + frameShift e x) T < 0 := by
    refine eventually_all.mpr fun T => ?_
    by_cases h' : T.Nonempty ∧ T ≠ univ ∧ T ≠ J₀
    · filter_upwards [((continuous_subsetExponent b w e T).continuousAt
        (x := x₀)).eventually_lt_const (hJ T h'.1 h'.2.1 h'.2.2)] with x hx _ _ _
      exact hx
    · exact Eventually.of_forall fun x b₁ b₂ b₃ => absurd ⟨b₁, b₂, b₃⟩ h'
  filter_upwards [h, hopen] with x h1 hx
  rw [hback] at h1
  refine ⟨hx, fun h2 => ?_, fun h2 => ⟨wall_strict (hcrit' x) ((hback x).trans h2) (htrans hx),
    h1.2 h2⟩⟩
  have hs : IsStrict b (w + frameShift e x) := fun T b₁ b₂ => by
    by_cases h' : T = J₀
    · rwa [h']
    · exact hx T b₁ b₂ h'
  rw [h1.1 h2, blockDensity_comp ε (.inl p₁) p hb (hcrit x) hs]

/-! ### Explicit densities -/

/-- The density of one label at its critical drift. -/
theorem blockDensity_single {b w : V} (hb : b ≠ 0) (hcrit : 2 * ⟪w, b⟫ + ‖b‖ ^ 2 = 0) :
    blockDensity (0 : Fin 1) (fun _ => b) w = ‖b‖ ^ 2 := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_single_error hb ‖w‖
  have hc' : subsetExponent (fun _ : Fin 1 => b) w univ = 0 :=
    (subsetExponent_single b w).trans hcrit
  have hs : IsStrict (fun _ : Fin 1 => b) w := fun T h0 h1 => by
    refine absurd (eq_univ_iff_forall.mpr fun i => ?_) h1
    obtain ⟨j, hj⟩ := h0
    rwa [Subsingleton.elim i j]
  refine tendsto_nhds_unique (tendsto_blockSum (0 : Fin 1) (fun _ => hb) hc' hs).2 ?_
  have h2 (K : ℕ) : ∑' g : Pinned (0 : Fin 1), blockTerm K (fun _ => b) w g.1 =
      singleTerm K b w := by
    have h3 (g : Pinned (0 : Fin 1)) : g = ⟨0, rfl⟩ :=
      Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact g.2)
    rw [tsum_eq_single (⟨0, rfl⟩ : Pinned (0 : Fin 1)) fun g hg => absurd (h3 g) hg]
    rfl
  simp only [h2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => h w le_rfl hcrit K) ?_
  have h3 : Tendsto (fun K : ℕ => Real.exp (-(c * K))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa using h3.const_mul C

/-- The density of two labels at a strict drift. -/
theorem blockDensity_pair (hr : PlanarRecordLimit) (hk : PlanarKernelLimit) {u v ξ : V}
    (hm : 0 < gramMinor u v) (hξ : ⟪ξ, u + v⟫ = 0) (hs : IsStrict ![u, v] (pairDrift u v ξ)) :
    blockDensity (0 : Fin 2) ![u, v] (pairDrift u v ξ) = pairLimit u v ξ := by
  have h1 := hs {0} (singleton_nonempty _) (by decide)
  have h2 := hs {1} (singleton_nonempty _) (by decide)
  rw [subsetExponent_pair, sum_singleton] at h1 h2
  have h1' : 2 * ⟪pairDrift u v ξ, u⟫ + ‖u‖ ^ 2 < 0 := h1
  have h2' : 2 * ⟪pairDrift u v ξ, v⟫ + ‖v‖ ^ 2 < 0 := h2
  rw [pairDrift, inner_add_left, inner_neg_left, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq] at h1' h2'
  rw [real_inner_comm u v] at h1'
  have h3 : ⟪ξ, u⟫ + ⟪ξ, v⟫ = 0 := by rwa [← inner_add_right]
  have h4 : |⟪ξ, u⟫| < ⟪u, v⟫ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h5 := pair_blockMoment_eq hr hk (b := ![u, v]) (ξ := ξ) hm hξ (by
    change 2 * |⟪ξ, u⟫| < ⟪u, v⟫
    linarith)
  have h6 : (2 : ℝ) • (pairDrift u v ξ + ∑ i, ![u, v] i) = u + v + (2 : ℝ) • ξ := by
    rw [Fin.sum_univ_two, pairDrift]
    change (2 : ℝ) • (-((1 / 2 : ℝ) • (u + v)) + ξ + (u + v)) = _
    module
  have h7 : (2 : ℝ) • pairDrift u v ξ = -(u + v) + (2 : ℝ) • ξ := by
    rw [pairDrift]
    module
  rw [blockDensity, h6, h7]
  exact h5

omit [FiniteDimensional ℝ V] in
/-- The limit value of a pair is even in the displacement. -/
theorem pairLimit_neg (u v ξ : V) : pairLimit u v (-ξ) = pairLimit u v ξ := by
  rw [pairLimit, pairLimit, inner_neg_left, mul_neg, neg_div, pairDensity_neg]

end HearingTetrahedra.LowContactFormula
