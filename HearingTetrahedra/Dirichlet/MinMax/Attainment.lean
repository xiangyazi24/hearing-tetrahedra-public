import HearingTetrahedra.Dirichlet.EigenvalueGrowth
import HearingTetrahedra.Dirichlet.MinMax.Conjugation
import HearingTetrahedra.Dirichlet.MinMax.Variational
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The upper Courant–Fischer bound

The energy representatives of the first `k` eigenvectors and their conjugates span a space on
which the energy is at most the `k`-th eigenvalue times the mass. This space contains `k`
independent vectors fixed by conjugation. Real tests approximate them in energy, and strict
inequality of quadratic forms on the compact coefficient sphere survives a small perturbation.
Hence some independent family of `k` real tests has Rayleigh maximum arbitrarily close to the
`k`-th eigenvalue.
-/

noncomputable section
namespace HearingTetrahedra.Dirichlet

open TetraGram MeasureTheory Set TopologicalSpace Filter Module
open scoped Distributions ContDiff Topology InnerProductSpace BigOperators ComplexConjugate
open OpenProblems.QEDM009

section Antiunitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An antiunitary involution is additive. -/
private theorem antiunitary_add {C : E → E} (hinv : ∀ x, C (C x) = x)
    (hC : ∀ x y, inner ℂ (C x) (C y) = conj (inner ℂ x y)) (x y : E) :
    C (x + y) = C x + C y := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨w, rfl⟩ : ∃ w, C w = z := ⟨C z, hinv z⟩
  rw [inner_add_left, hC, hC, hC, inner_add_left, map_add]

/-- An antiunitary involution is conjugate homogeneous. -/
private theorem antiunitary_smul {C : E → E} (hinv : ∀ x, C (C x) = x)
    (hC : ∀ x y, inner ℂ (C x) (C y) = conj (inner ℂ x y)) (a : ℂ) (x : E) :
    C (a • x) = conj a • C x := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨w, rfl⟩ : ∃ w, C w = z := ⟨C z, hinv z⟩
  rw [inner_smul_left, hC, hC, inner_smul_left, map_mul]

/-- The sum of a vector and its conjugate is fixed by conjugation. -/
private theorem antiunitary_invariant {C : E → E} (hinv : ∀ x, C (C x) = x)
    (hC : ∀ x y, inner ℂ (C x) (C y) = conj (inner ℂ x y)) (x : E) :
    C (x + C x) = x + C x := by
  rw [antiunitary_add hinv hC, hinv, add_comm]

/-- If real parts of a dense family lie in `D`, then every fixed vector lies in the closure
of `D`. -/
private theorem invariant_mem_closure {X : Type*} {C : E → E} (hcont : Continuous C) {T : X → E}
    (hT : DenseRange T) {D : Set E} (hD : ∀ f, (2⁻¹ : ℂ) • (T f + C (T f)) ∈ D) {v : E}
    (hv : C v = v) : v ∈ closure D := by
  have hP : Continuous fun x : E => (2⁻¹ : ℂ) • (x + C x) :=
    (continuous_id.add hcont).const_smul _
  have h := map_mem_closure hP (hT v) (t := D) (by
    rintro _ ⟨f, rfl⟩
    exact hD f)
  have hfix : (2⁻¹ : ℂ) • (v + C v) = v := by
    rw [hv, ← two_smul ℂ v, smul_smul]
    norm_num
  exact hfix ▸ h

end Antiunitary

section Abstract

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The energy representative of an eigenvector maps to that eigenvector. -/
private theorem representative_map (J : E →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ}
    (hpos : ∀ n, 0 < val n) (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) (n : ℕ) :
    J ((val n : ℂ) • J.adjoint (b n)) = b n := by
  have hne : (val n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos n).ne'
  rw [map_smul, heig, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- A vector supported on finitely many eigenvectors of value at most `L` has energy at most
`L` times its mass. -/
private theorem energy_le_of_support (J : E →L[ℂ] H) (hJ : Function.Injective J)
    (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ} (hpos : ∀ n, 0 < val n)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {F : Finset ℕ} {L : ℝ}
    (hF : ∀ n ∈ F, val n ≤ L) (w : E) (hw : ∀ n ∉ F, inner ℂ (b n) (J w) = 0) :
    ‖w‖ ^ 2 ≤ L * ‖J w‖ ^ 2 := by
  let c : ℕ → ℂ := fun n => inner ℂ (b n) (J w)
  let e : ℕ → E := fun n => (val n : ℂ) • J.adjoint (b n)
  have hx : J w = ∑ n ∈ F, c n • b n := by
    have h1 := b.hasSum_repr (J w)
    have h2 : HasSum (fun n => b.repr (J w) n • b n) (∑ n ∈ F, b.repr (J w) n • b n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by
        rw [b.repr_apply_apply, hw n hn, zero_smul])
    rw [h1.unique h2]
    apply Finset.sum_congr rfl
    intro n _
    rw [b.repr_apply_apply]
  have hwe : w = ∑ n ∈ F, c n • e n := by
    apply hJ
    rw [map_sum, hx]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul, representative_map J b hpos heig]
  have he : ∀ n, inner ℂ (e n) w = (val n : ℂ) * c n := by
    intro n
    change inner ℂ ((val n : ℂ) • J.adjoint (b n)) w = _
    rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, Complex.conj_ofReal]
  have hA : inner ℂ w w = ((∑ n ∈ F, val n * ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      inner ℂ w w = inner ℂ (∑ n ∈ F, c n • e n) w := by rw [← hwe]
      _ = ∑ n ∈ F, conj (c n) * ((val n : ℂ) * c n) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro n _
        rw [inner_smul_left, he n]
      _ = _ := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
        ring
  have hB : inner ℂ (J w) (J w) = ((∑ n ∈ F, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      inner ℂ (J w) (J w) = inner ℂ (∑ n ∈ F, c n • b n) (J w) := by rw [← hx]
      _ = ∑ n ∈ F, conj (c n) * c n := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro n _
        rw [inner_smul_left]
      _ = _ := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [Complex.ofReal_pow, ← Complex.conj_mul']
  have hA' : ‖w‖ ^ 2 = ∑ n ∈ F, val n * ‖c n‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hA]
    exact Complex.ofReal_re _
  have hB' : ‖J w‖ ^ 2 = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hB]
    exact Complex.ofReal_re _
  rw [hA', hB', Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hF n hn) (sq_nonneg _)

/-- Conjugates of eigenvectors are orthogonal to eigenvectors of different value. -/
private theorem inner_conj_eq_zero (J : E →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ}
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {CH : H → H}
    (hinv : ∀ x, CH (CH x) = x)
    (hCH : ∀ x y, inner ℂ (CH x) (CH y) = conj (inner ℂ x y))
    (hcomm : ∀ x, J (J.adjoint (CH x)) = CH (J (J.adjoint x))) {m n : ℕ} (h : val m ≠ val n) :
    inner ℂ (b n) (CH (b m)) = 0 := by
  have h1 : J (J.adjoint (CH (b m))) = ((val m : ℂ)⁻¹) • CH (b m) := by
    rw [hcomm, heig, antiunitary_smul hinv hCH, map_inv₀, Complex.conj_ofReal]
  have h2 : inner ℂ (b n) (J (J.adjoint (CH (b m)))) =
      ((val n : ℂ)⁻¹) * inner ℂ (b n) (CH (b m)) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      heig, inner_smul_left, map_inv₀, Complex.conj_ofReal]
  rw [h1, inner_smul_right] at h2
  by_contra hz
  have h3 := mul_right_cancel₀ hz h2
  exact h (Complex.ofReal_injective (inv_injective h3))

/-- There are `k` independent energy vectors fixed by conjugation whose combinations have energy
at most the `k`-th eigenvalue times their mass. -/
private theorem exists_invariant_family (J : E →L[ℂ] H) (hJ : Function.Injective J)
    (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ} (hpos : ∀ n, 0 < val n) (hmono : Monotone val)
    (hfin : ∀ r, {n | val n ≤ r}.Finite)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {CE : E → E} {CH : H → H}
    (hEinv : ∀ x, CE (CE x) = x)
    (hCE : ∀ x y, inner ℂ (CE x) (CE y) = conj (inner ℂ x y))
    (hHinv : ∀ x, CH (CH x) = x)
    (hCH : ∀ x y, inner ℂ (CH x) (CH y) = conj (inner ℂ x y))
    (hJC : ∀ x, J (CE x) = CH (J x))
    (hcomm : ∀ x, J (J.adjoint (CH x)) = CH (J (J.adjoint x))) (k : ℕ) :
    ∃ v : Fin k → E, (∀ i, CE (v i) = v i) ∧ LinearIndependent ℂ (fun i => J (v i)) ∧
      ∀ c : Fin k → ℝ, ‖∑ i, (c i : ℂ) • v i‖ ^ 2 ≤
        val (k - 1) * ‖J (∑ i, (c i : ℂ) • v i)‖ ^ 2 := by
  let e : ℕ → E := fun n => (val n : ℂ) • J.adjoint (b n)
  have hJe : ∀ n, J (e n) = b n := representative_map J b hpos heig
  let p : Fin k ⊕ Fin k → E := Sum.elim (fun i => e i + CE (e i))
    (fun i => Complex.I • e i + CE (Complex.I • e i))
  have hI : ∀ x, CE (Complex.I • x) = -(Complex.I • CE x) := by
    intro x
    rw [antiunitary_smul hEinv hCE, Complex.conj_I, neg_smul]
  have : FiniteDimensional ℂ (Submodule.span ℂ (range p)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range p)
  have hmem : ∀ i : Fin k, e i ∈ Submodule.span ℂ (range p) := by
    intro i
    have h1 : p (Sum.inl i) ∈ Submodule.span ℂ (range p) := Submodule.subset_span ⟨_, rfl⟩
    have h2 : p (Sum.inr i) ∈ Submodule.span ℂ (range p) := Submodule.subset_span ⟨_, rfl⟩
    have h : e i = (2⁻¹ : ℂ) • p (Sum.inl i) + (-(2⁻¹ * Complex.I)) • p (Sum.inr i) := by
      change e i = (2⁻¹ : ℂ) • (e i + CE (e i)) +
        (-(2⁻¹ * Complex.I)) • (Complex.I • e i + CE (Complex.I • e i))
      rw [hI]
      have hII : (2⁻¹ * Complex.I) * Complex.I = -(2⁻¹ : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
      have hx : ∀ x : E, (-(2⁻¹ * Complex.I)) • (Complex.I • x) = (2⁻¹ : ℂ) • x := by
        intro x
        rw [smul_smul, neg_mul, hII, neg_neg]
      rw [smul_add (-(2⁻¹ * Complex.I)), smul_neg, hx, hx]
      module
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  have hliJ : LinearIndependent ℂ (fun i : Fin k => J (e i)) := by
    simp only [hJe]
    exact (b.orthonormal.comp (fun i : Fin k => (i : ℕ)) Fin.val_injective).linearIndependent
  have hli : LinearIndependent ℂ (fun i : Fin k => e i) :=
    LinearIndependent.of_comp J.toLinearMap hliJ
  have hle : k ≤ finrank ℂ (Submodule.span ℂ (range p)) := by
    calc
      k = finrank ℂ (Submodule.span ℂ (range fun i : Fin k => e i)) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact hmem i))
  obtain ⟨f, hfS, -, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range p)
  have horth : ∀ n, val (k - 1) < val n → ∀ j, inner ℂ (b n) (J (p j)) = 0 := by
    intro n hn j
    have hlt : ∀ i : Fin k, val i < val n := fun i => (hmono (by omega)).trans_lt hn
    have h1 : ∀ i : Fin k, inner ℂ (b n) (b i) = 0 := fun i =>
      b.orthonormal.2 (fun h => (hlt i).ne (by rw [h]))
    have h2 : ∀ i : Fin k, inner ℂ (b n) (CH (b i)) = 0 := fun i =>
      inner_conj_eq_zero J b heig hHinv hCH hcomm (hlt i).ne
    rcases j with i | i
    · change inner ℂ (b n) (J (e i + CE (e i))) = 0
      rw [map_add, hJC, hJe, inner_add_right, h1, h2, add_zero]
    · change inner ℂ (b n) (J (Complex.I • e i + CE (Complex.I • e i))) = 0
      have a1 : J (Complex.I • e i) = Complex.I • b i := by rw [map_smul, hJe]
      have a2 : J (CE (Complex.I • e i)) = -(Complex.I • CH (b i)) := by
        rw [hI, map_neg, map_smul, hJC, hJe]
      rw [map_add, a1, a2, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
        h1, h2, mul_zero, neg_zero, add_zero]
  refine ⟨fun i => f (Fin.castLE hle i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := hfS (Fin.castLE hle i)
    change CE (f (Fin.castLE hle i)) = f (Fin.castLE hle i)
    rw [← hj]
    rcases j with j | j
    · exact antiunitary_invariant hEinv hCE (e j)
    · exact antiunitary_invariant hEinv hCE (Complex.I • e j)
  · exact (hfli.comp _ (Fin.castLE_injective hle)).map' J.toLinearMap (LinearMap.ker_eq_bot.mpr hJ)
  · intro c
    refine energy_le_of_support J hJ b hpos heig (F := (hfin (val (k - 1))).toFinset) ?_ _ ?_
    · intro n hn
      exact (hfin (val (k - 1))).mem_toFinset.mp hn
    · intro n hn
      have hn' : val (k - 1) < val n := by
        by_contra h
        exact hn ((hfin (val (k - 1))).mem_toFinset.mpr (not_lt.mp h))
      rw [map_sum, inner_sum]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨j, hj⟩ := hfS (Fin.castLE hle i)
      have hz : inner ℂ (b n) (J (f (Fin.castLE hle i))) = 0 := by
        rw [← hj]
        exact horth n hn' j
      rw [map_smul, inner_smul_right]
      exact mul_eq_zero_of_right _ hz

omit [CompleteSpace H] [CompleteSpace E] in
/-- A strict bound between two quadratic forms on an independent family persists for nearby
families. -/
private theorem eventually_strict_bound (J : E →L[ℂ] H) {k : ℕ} {v : Fin k → E}
    (hli : LinearIndependent ℂ (fun i => J (v i))) {L ε : ℝ} (hε : 0 < ε)
    (hL : ∀ c : Fin k → ℝ, ‖∑ i, (c i : ℂ) • v i‖ ^ 2 ≤ L * ‖J (∑ i, (c i : ℂ) • v i)‖ ^ 2) :
    ∀ᶠ g : Fin k → E in 𝓝 v, ∀ c : Fin k → ℝ, c ≠ 0 →
      ‖∑ i, (c i : ℂ) • g i‖ ^ 2 < (L + ε) * ‖J (∑ i, (c i : ℂ) • g i)‖ ^ 2 := by
  have hsum : Continuous fun z : (Fin k → E) × (Fin k → ℝ) => ∑ i, (z.2 i : ℂ) • z.1 i := by
    fun_prop
  have hleft : Continuous fun z : (Fin k → E) × (Fin k → ℝ) =>
      ‖∑ i, (z.2 i : ℂ) • z.1 i‖ ^ 2 := hsum.norm.pow 2
  have hright : Continuous fun z : (Fin k → E) × (Fin k → ℝ) =>
      (L + ε) * ‖J (∑ i, (z.2 i : ℂ) • z.1 i)‖ ^ 2 :=
    continuous_const.mul ((J.continuous.comp hsum).norm.pow 2)
  have hev := (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun g c => ‖∑ i, (c i : ℂ) • g i‖ ^ 2 <
      (L + ε) * ‖J (∑ i, (c i : ℂ) • g i)‖ ^ 2) (by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hne : J (∑ i, (c i : ℂ) • v i) ≠ 0 := by
      intro hz
      apply hc0
      rw [map_sum] at hz
      simp only [map_smul] at hz
      funext i
      exact Complex.ofReal_eq_zero.mp
        (Fintype.linearIndependent_iff.mp hli (fun i => (c i : ℂ)) hz i)
    have hpos : 0 < ‖J (∑ i, (c i : ℂ) • v i)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hlt : ‖∑ i, (c i : ℂ) • v i‖ ^ 2 < (L + ε) * ‖J (∑ i, (c i : ℂ) • v i)‖ ^ 2 := by
      have h := hL c
      have h' := mul_pos hε hpos
      linarith
    exact (isOpen_lt hleft hright).mem_nhds hlt)
  filter_upwards [hev] with g hg c hc
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ha : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hsc : ∑ i, (c i : ℂ) • g i = (‖c‖ : ℂ) • ∑ i, (((‖c‖⁻¹ • c) i : ℝ) : ℂ) • g i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  have h := mul_lt_mul_of_pos_left (hg _ ha) (pow_pos hr 2)
  rw [hsc, map_smul, norm_smul, norm_smul, Complex.norm_real, norm_norm, mul_pow, mul_pow,
    mul_left_comm]
  exact h

/-- A set whose closure contains every fixed vector contains `k` vectors whose nontrivial real
combinations have energy strictly below the `k`-th eigenvalue plus `ε`, times their mass. -/
private theorem exists_family_strict_bound (J : E →L[ℂ] H) (hJ : Function.Injective J)
    (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ} (hpos : ∀ n, 0 < val n) (hmono : Monotone val)
    (hfin : ∀ r, {n | val n ≤ r}.Finite)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {CE : E → E} {CH : H → H}
    (hEinv : ∀ x, CE (CE x) = x)
    (hCE : ∀ x y, inner ℂ (CE x) (CE y) = conj (inner ℂ x y))
    (hHinv : ∀ x, CH (CH x) = x)
    (hCH : ∀ x y, inner ℂ (CH x) (CH y) = conj (inner ℂ x y))
    (hJC : ∀ x, J (CE x) = CH (J x))
    (hcomm : ∀ x, J (J.adjoint (CH x)) = CH (J (J.adjoint x))) {D : Set E}
    (hD : ∀ v, CE v = v → v ∈ closure D) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin k → E, (∀ i, g i ∈ D) ∧ ∀ c : Fin k → ℝ, c ≠ 0 →
      ‖∑ i, (c i : ℂ) • g i‖ ^ 2 < (val (k - 1) + ε) * ‖J (∑ i, (c i : ℂ) • g i)‖ ^ 2 := by
  obtain ⟨v, hfix, hli, hL⟩ := exists_invariant_family J hJ b hpos hmono hfin heig hEinv hCE hHinv
    hCH hJC hcomm k
  have hv : v ∈ closure (Set.pi univ fun _ : Fin k => D) := by
    rw [closure_pi_set]
    exact fun i _ => hD (v i) (hfix i)
  obtain ⟨g, hg, hb⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually
    (eventually_strict_bound J hli hε hL)).exists
  exact ⟨g, fun i => hg i (mem_univ i), hb⟩

/-- Realization of the strict bound by a class `Y` of real tests with complexification `cplx`,
inside a dense complex test space `X`. -/
private theorem exists_tests_family {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    (J : E →L[ℂ] H) (hJ : Function.Injective J)
    (b : HilbertBasis ℕ ℂ H) {val : ℕ → ℝ} (hpos : ∀ n, 0 < val n) (hmono : Monotone val)
    (hfin : ∀ r, {n | val n ≤ r}.Finite)
    (heig : ∀ n, J (J.adjoint (b n)) = ((val n : ℂ)⁻¹) • b n) {CE : E → E} {CH : H → H}
    (hEinv : ∀ x, CE (CE x) = x)
    (hCE : ∀ x y, inner ℂ (CE x) (CE y) = conj (inner ℂ x y))
    (hHinv : ∀ x, CH (CH x) = x)
    (hCH : ∀ x y, inner ℂ (CH x) (CH y) = conj (inner ℂ x y))
    (hJC : ∀ x, J (CE x) = CH (J x))
    (hcomm : ∀ x, J (J.adjoint (CH x)) = CH (J (J.adjoint x)))
    (hcont : Continuous CE) (T : X →ₗ[ℂ] E) (hT : DenseRange T) (V : X → H)
    (hV : ∀ f, J (T f) = V f) (conjX : X → X) (hconj : ∀ f, CE (T f) = T (conjX f))
    (cplx : Y → X) (re : X → Y) (hre : ∀ f, (2⁻¹ : ℂ) • (f + conjX f) = cplx (re f))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Fin k → Y, ∀ c : Fin k → ℝ, c ≠ 0 →
      ‖∑ i, (c i : ℂ) • T (cplx (f i))‖ ^ 2 <
        (val (k - 1) + ε) * ‖∑ i, (c i : ℂ) • V (cplx (f i))‖ ^ 2 := by
  have hD : ∀ v, CE v = v → v ∈ closure (range fun y : Y => T (cplx y)) := fun v hv =>
    invariant_mem_closure hcont hT (D := range fun y : Y => T (cplx y)) (fun f => by
      refine ⟨re f, ?_⟩
      change T (cplx (re f)) = _
      rw [hconj, ← map_add, ← map_smul, hre]) hv
  obtain ⟨g, hg, hb⟩ := exists_family_strict_bound J hJ b hpos hmono hfin heig hEinv hCE hHinv
    hCH hJC hcomm hD k hε
  choose f hf using hg
  refine ⟨f, fun c hc => ?_⟩
  have h := hb c hc
  have h1 : ∑ i, (c i : ℂ) • g i = ∑ i, (c i : ℂ) • T (cplx (f i)) :=
    Finset.sum_congr rfl fun i _ => by rw [← hf i]
  rw [h1, map_sum] at h
  simp only [map_smul, hV] at h
  exact h

end Abstract

/-- Only finitely many Dirichlet eigenvalues lie below a given bound. -/
theorem DirichletEigenbasis.finite_value_le {U : Opens Point} (B : DirichletEigenbasis U)
    (r : ℝ) : {n | B.value n ≤ r}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (B.value_tendsto.eventually (eventually_gt_atTop r))
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra h
  exact (hN n (not_lt.mp h)).not_ge hn

/-- The real part of a complex test satisfies the real test predicate. -/
private theorem isTestFn_reTest {U : Opens Point} (f : 𝓓(U, ℂ)) :
    IsTestFn (U : Set Point) (reTest f) :=
  ⟨contDiff_infty.mp (reTest f).contDiff, (reTest f).hasCompactSupport,
    (reTest f).tsupport_subset⟩

/-- Averaging a complex test with its conjugate gives the complexified real part. -/
private theorem half_add_conjTest {U : Opens Point} (f : 𝓓(U, ℂ)) :
    (2⁻¹ : ℂ) • (f + conjTest f) = complexTest (realTest U (reTest f) (isTestFn_reTest f)) := by
  apply TestFunction.ext
  intro x
  change (2⁻¹ : ℂ) * (f x + conj (f x)) = ((f x).re : ℂ)
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_cancel_left₀]
  exact two_ne_zero

/-- Some real tests have all nontrivial real combinations with energy strictly below the `k`-th
eigenvalue plus `ε`, times their mass. -/
private theorem exists_tests_strict_bound {U : Opens Point}
    (hU : Bornology.IsBounded (U : Set Point)) (B : DirichletEigenbasis U) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : Fin k → {u : E3 → ℝ // IsTestFn (U : Set Point) u}, ∀ c : Fin k → ℝ, c ≠ 0 →
      ‖∑ i, (c i : ℂ) • testEnergy U (complexTest (realTest U (f i).1 (f i).2))‖ ^ 2 <
        (B.value (k - 1) + ε) *
          ‖∑ i, (c i : ℂ) • testValue U (complexTest (realTest U (f i).1 (f i).2))‖ ^ 2 := by
  have hJ := inclusion_injective hU
  have hfin := B.finite_value_le
  have hdense : DenseRange (testEnergy U) := dense_toClosedRange (gradientLp U)
  have heig : ∀ n, inclusion U ((inclusion U).adjoint (B.basis n)) =
      ((B.value n : ℂ)⁻¹) • B.basis n := fun n => resolvent_apply_eigenbasis B n
  have hcomm : ∀ x : Physical U, inclusion U ((inclusion U).adjoint (physicalConj U x)) =
      physicalConj U (inclusion U ((inclusion U).adjoint x)) := fun x => resolvent_conj hU x
  have hEinv : ∀ x : Energy U, energyConj U (energyConj U x) = x := energyConj_involutive
  have hCE : ∀ x y : Energy U, inner ℂ (energyConj U x) (energyConj U y) =
      conj (inner ℂ x y) := energyConj_inner
  have hHinv : ∀ x : Physical U, physicalConj U (physicalConj U x) = x := physicalConj_involutive
  have hCH : ∀ x y : Physical U, inner ℂ (physicalConj U x) (physicalConj U y) =
      conj (inner ℂ x y) := physicalConj_inner
  have hJC := inclusion_conj hU
  have hcont : Continuous (energyConj U) := (energyConj U).continuous
  have hV := inclusion_on_test hU
  have hconj : ∀ f : 𝓓(U, ℂ), energyConj U (testEnergy U f) = testEnergy U (conjTest f) :=
    energyConj_testEnergy
  exact exists_tests_family (H := Physical U) (E := Energy U) (X := 𝓓(U, ℂ))
    (Y := {u : E3 → ℝ // IsTestFn (U : Set Point) u}) (inclusion U) hJ B.basis B.value_pos
    B.value_monotone hfin heig (CE := fun x => energyConj U x) (CH := fun x => physicalConj U x)
    hEinv hCE hHinv hCH hJC hcomm hcont (testEnergy U) hdense (fun f => testValue U f) hV
    conjTest hconj (fun u => complexTest (realTest U u.1 u.2))
    (fun f => ⟨reTest f, isTestFn_reTest f⟩) half_add_conjTest k hε

/-- The quadratic form bound for embedded tests is the bound between energy and mass. -/
private theorem energy_lt_of_norm_lt {U : Opens Point} {k : ℕ} (φ : Fin k → E3 → ℝ)
    (hφ : ∀ i, IsTestFn (U : Set Point) (φ i)) (c : Fin k → ℝ) {M : ℝ}
    (h : ‖∑ i, (c i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2 <
      M * ‖∑ i, (c i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2) :
    energy (∑ i, c i • φ i) < M * massSq (∑ i, c i • φ i) := by
  have hE : ‖∑ i, (c i : ℂ) • testEnergy U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2 =
      energy (∑ i, c i • φ i) :=
    (congrArg (fun y : Energy U => ‖y‖ ^ 2) (testEnergy_testSynthesis φ hφ c)).symm.trans
      (energy_testSynthesis φ hφ c).symm
  have hM : ‖∑ i, (c i : ℂ) • testValue U (complexTest (realTest U (φ i) (hφ i)))‖ ^ 2 =
      massSq (∑ i, c i • φ i) :=
    (congrArg (fun y : Physical U => ‖y‖ ^ 2) (testValue_testSynthesis φ hφ c)).symm.trans
      (massSq_testSynthesis φ hφ c).symm
  exact hE.symm.trans_lt (h.trans_eq (congrArg (fun r : ℝ => M * r) hM))

/-- For every `ε > 0` there is an independent family of `k` real tests whose Rayleigh maximum is
at most the `k`-th Dirichlet eigenvalue plus `ε`. -/
theorem exists_maxRayleigh_le {U : Opens Point} (hU : Bornology.IsBounded (U : Set Point))
    (B : DirichletEigenbasis U) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Fin k → E3 → ℝ, (∀ i, IsTestFn (U : Set Point) (φ i)) ∧ LinearIndependent ℝ φ ∧
      maxRayleigh φ ≤ B.value (k - 1) + ε := by
  obtain ⟨f, hf⟩ := exists_tests_strict_bound hU B k hε
  let φ : Fin k → E3 → ℝ := fun i => (f i).1
  have hφ : ∀ i, IsTestFn (U : Set Point) (φ i) := fun i => (f i).2
  have hbound : ∀ c : Fin k → ℝ, c ≠ 0 →
      energy (∑ i, c i • φ i) < (B.value (k - 1) + ε) * massSq (∑ i, c i • φ i) :=
    fun c hc => energy_lt_of_norm_lt φ hφ c (hf c hc)
  have hE : ∀ u : E3 → ℝ, 0 ≤ energy u := fun u => integral_nonneg fun x => sq_nonneg _
  have hli : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hz
    by_contra! hne
    have hc : c ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      exact fun h => hi (congrFun h i)
    have h := hbound c hc
    have hm : massSq (∑ i, c i • φ i) = 0 := by
      rw [hz]
      simp [massSq]
    rw [hm, mul_zero] at h
    exact h.not_ge (hE _)
  refine ⟨φ, hφ, hli, ?_⟩
  obtain ⟨c, hc, hmax, -⟩ := exists_maxRayleigh hk φ hφ hli
  rw [hmax]
  exact (div_le_iff₀ (massSq_pos_of_linearIndependent φ hφ hli hc)).mpr (hbound c hc).le

end HearingTetrahedra.Dirichlet
