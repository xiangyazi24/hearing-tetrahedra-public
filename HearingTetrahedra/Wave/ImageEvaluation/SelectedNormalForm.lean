import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The normal form of a selected trace

A selected trace of a carrier that passes a cover by sections agrees up to rapid decay with a
sum of traces, one for every section. In each of them the section is passed during the first
gap, the marks after the first two have prescribed laws of the delays between them, and the
joint density of the first delay and the total delay depends only on the sampling. The first
moment of this density in the first delay is the total delay times the window density.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff
open HearingTetrahedra.TetraGram HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {m r : ℕ} {v : Fin 4 → Point} {L : ℝ}

/-- Every fine sampling of a total delay in `R` meets all windows, and its first delays and total
delays are admitted. -/
structure WindowData.Fine (W : WindowData r) (η : ℝ) (R : Set ℝ) : Prop where
  /-- The mesh is positive. -/
  pos : 0 < η
  /-- The mesh is at most the bound of the first gap. -/
  le : η ≤ W.η
  /-- The mesh is smaller than the total delays. -/
  long : ∀ T ∈ R, η ≤ T
  /-- Every window contains an interval of the length of the mesh. -/
  interval : ∀ l, ∃ c, 0 ≤ c ∧ Icc c (c + η) ⊆ W.V l ∧ ∀ T ∈ R, c + η ≤ T
  /-- The first gaps and the total delays are admitted. -/
  mem : ∀ a, 0 < a → a < η → ∀ T ∈ R, (a, T) ∈ W.D

/-- A set of delays that meets `r` ordered windows after the first gap has at least `r` marks after
the first two. -/
theorem WindowData.le_of_clear (W : WindowData r) {S : Set (Fin (m + 2) → ℝ)}
    (h : Clear W.V W.D S) (hS : S.Nonempty) : r ≤ m := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨h1, h2, h3⟩ := h s hs
  choose f hf using h3
  have hmono : Monotone (markTime s) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact (markTime_lt h1 h).le
    · rw [h]
  have hf1 (k) : 2 ≤ (f k : ℕ) := by
    by_contra hc
    have h4 : f k ≤ 1 := by
      rw [Fin.le_def]
      simp only [Fin.val_one]
      omega
    have h5 := hmono h4
    rw [markTime_one] at h5
    exact absurd (W.after k _ (hf k)) (not_lt.mpr (h5.trans (W.first _ h2)))
  have hf2 : StrictMono f := fun a b hab => by
    by_contra hc
    exact absurd (W.ordered a b hab _ (hf a) _ (hf b)) (not_lt.mpr (hmono (not_lt.mp hc)))
  let g : Fin r → Fin m := fun k => ⟨f k - 2, by have := hf1 k; have := (f k).isLt; omega⟩
  have hg : Function.Injective g := fun a b hab => by
    apply hf2.injective
    apply Fin.ext
    have h4 : (f a : ℕ) - 2 = f b - 2 := congrArg Fin.val hab
    have := hf1 a
    have := hf1 b
    omega
  simpa using Fintype.card_le_of_injective g hg

/-- Relabelled fine samplings are clear. -/
theorem WindowData.Fine.clear {W : WindowData r} {η : ℝ} {θ : (Fin (m + 2) → ℝ) → ℝ} {ρ : ℝ → ℝ}
    (hW : W.Fine η (tsupport ρ)) (hθ : Sampling θ ρ η) (j : Fin (m + 2)) :
    Clear W.V W.D (tsupport (rotatedLaw θ j)) := fun s hs => by
  obtain ⟨h1, h2⟩ := Sampling.rotated hθ j hs
  refine ⟨fun i => (h1 i).1, hW.mem _ (h1 0).1 (h1 0).2 _ h2, fun l => ?_⟩
  obtain ⟨c, hc, hsub, hT⟩ := hW.interval l
  obtain ⟨i, hi⟩ := exists_mark_in (fun i => (h1 i).2) hc (hT _ h2) hW.pos
  exact ⟨i, hsub hi⟩

/-- The integrals of the summed relabelled law against functions of the first delay and the total
delay. -/
theorem integral_cycleLaw {θ : (Fin (m + 1) → ℝ) → ℝ} (h : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) {F : ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    ∫ s, (cycleLaw θ s : ℂ) * F (s 0) (∑ l, s l) =
      ∑ j, ∫ s, (θ s : ℂ) * F (s j) (∑ l, s l) := by
  have hint (j : Fin (m + 1)) :
      Integrable fun s => (rotatedLaw θ j s : ℂ) * F (s 0) (∑ l, s l) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Complex.continuous_ofReal.comp (contDiff_rotatedLaw h j).continuous).mul
        (hF.comp (f := fun s : Fin (m + 1) → ℝ => (s 0, ∑ l, s l)) (by fun_prop))
    · exact ((hasCompactSupport_rotatedLaw hc j).comp_left (g := Complex.ofReal) rfl).mul_right
  simp only [cycleLaw, Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (Equiv.addRight j).symm.symm (MeasurableEquiv.refl ℝ)) :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _)
  rw [← h1.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun s => (θ s : ℂ) * F (s j) (∑ l, s l))]
  congr 1
  funext s
  have h2 : (MeasurableEquiv.arrowCongr' (Equiv.addRight j).symm.symm (MeasurableEquiv.refl ℝ)) s =
      fun i => s (i - j) := by
    funext i
    simp [MeasurableEquiv.arrowCongr', sub_eq_add_neg]
  have h3 : ∑ l, s (l - j) = ∑ l, s l := Equiv.sum_comp (Equiv.subRight j) s
  rw [h2, h3]
  simp [rotatedLaw]

/-- A continuous function whose integrals against all smooth tests agree with those of another
continuous function is equal to it. -/
private theorem eq_of_integral_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : ℝ → ℝ, Continuous φ → ∫ t, f t * (φ t : ℂ) = ∫ t, g t * (φ t : ℂ)) : f = g := by
  refine Continuous.ae_eq_iff_eq MeasureTheory.volume hf hg |>.mp ?_
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
    fun φ hφ _ => ?_
  simpa only [Complex.real_smul, mul_comm] using h φ hφ.continuous

/-- The first moment of the joint density in the first delay is the total delay times the window
density. -/
theorem first_moment_of_law {θ : (Fin (m + 1) → ℝ) → ℝ} {ρ : ℝ → ℝ} {η : ℝ}
    (hθ : Sampling θ ρ η) (hρ : Continuous ρ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g)
    (h : ∀ F : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
      ∑ j, ∫ s, (θ s : ℂ) * F (s j) (∑ l, s l) = ∫ p : ℝ × ℝ, (g p : ℂ) * F p.1 p.2) (T : ℝ) :
    ∫ a, a * g (a, T) = T * ρ T := by
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.2 * g (q.2, q.1) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul (hg.comp (contDiff_snd.prodMk contDiff_fst)))
  have hGc : HasCompactSupport fun q : ℝ × ℝ => ((q.2 * g (q.2, q.1) : ℝ) : ℂ) := by
    refine HasCompactSupport.comp_left (g := Complex.ofReal) ?_ rfl
    exact (hgc.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)).mul_left
  have h1 : (fun T => ∫ a, ((a * g (a, T) : ℝ) : ℂ)) = fun T => ((T * ρ T : ℝ) : ℂ) := by
    refine eq_of_integral_eq (contDiff_fiberIntegral hG hGc).continuous (by fun_prop) fun φ hφ => ?_
    have h2 := h (fun a T => ((a * φ T : ℝ) : ℂ)) (by fun_prop)
    have hint (j) : Integrable fun s => (θ s : ℂ) * ((s j * φ (∑ l, s l) : ℝ) : ℂ) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (Complex.continuous_ofReal.comp hθ.smooth.continuous).mul (by fun_prop)
      · exact (hθ.compact.comp_left (g := Complex.ofReal) rfl).mul_right
    rw [← integral_finsetSum _ fun j _ => hint j] at h2
    have h3 := hθ.law (fun T => ((T * φ T : ℝ) : ℂ)) (by fun_prop)
    have h4 : ∫ s, ∑ j, (θ s : ℂ) * ((s j * φ (∑ l, s l) : ℝ) : ℂ) =
        ∫ t, (ρ t : ℂ) * ((t * φ t : ℝ) : ℂ) := by
      rw [← h3]
      congr 1
      funext s
      rw [← Finset.mul_sum, Finset.sum_mul]
      push_cast
      rfl
    rw [h4] at h2
    have h5 : Integrable (fun p : ℝ × ℝ => (g p : ℂ) * ((p.1 * φ p.2 : ℝ) : ℂ))
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [← Measure.volume_eq_prod]
      apply Continuous.integrable_of_hasCompactSupport
      · exact (Complex.continuous_ofReal.comp hg.continuous).mul (by fun_prop)
      · exact (hgc.comp_left (g := Complex.ofReal) rfl).mul_right
    rw [Measure.volume_eq_prod, integral_prod_symm _ h5] at h2
    calc
      _ = ∫ T, ∫ a, (g (a, T) : ℂ) * ((a * φ T : ℝ) : ℂ) := by
        congr 1
        funext T
        rw [← integral_mul_const]
        congr 1
        funext a
        push_cast
        ring
      _ = ∫ t, (ρ t : ℂ) * ((t * φ t : ℝ) : ℂ) := h2.symm
      _ = _ := by
        congr 1
        funext t
        push_cast
        ring
  have h6 := congrFun h1 T
  simp only [integral_complex_ofReal] at h6
  exact_mod_cast h6

private theorem tsupport_zero_subset {E : Type*} [TopologicalSpace E] (S : Set E) :
    tsupport (0 : E → ℝ) ⊆ S := by
  simp [tsupport]

/-- The zero function is a weight for the zero law. -/
theorem RaySection.realizes_zero (X : RaySection v L) (ε : ℝ) :
    X.Realizes ε (0 : (Fin (m + 2) → ℝ) → ℝ) 0 := by
  have h0 (z : MarkedPoint (m + 1)) : z ∉ tsupport (0 : MarkedPoint (m + 1) → ℝ) := by
    simp [tsupport]
  refine ⟨contDiff_const, HasCompactSupport.zero, fun z hz => absurd hz (h0 z),
    fun z hz => absurd hz (h0 z), fun z y _ _ _ => ?_, fun z y _ _ _ => EventuallyEq.rfl⟩
  exact .of_forall fun u => by simp

/-- The normal form of a selected trace. The joint densities `g α` of the first delay and the total
delay depend only on the sampling; the prescribed laws and all windows are chosen beforehand. -/
theorem SectionCover.normal_form {ι : Type*} [Fintype ι] {K : Set Path} {X : ι → RaySection v L}
    {η ε : ℝ} (hX : SectionCover K X η) (forbidden : ForbiddenTrace)
    (hv : AffineIndependent ℝ v) (B : DirichletEigenbasis (tetrahedronInterior v))
    (hiso : IsolatedPeriod v L ε) {q : ι → ℕ} (W : ∀ α, WindowData (q α))
    (hsep : ∀ α, (X α).Separates (W α).U (W α).η) (hD : ∀ α, Admissible L (W α).η ε (W α).D)
    {κ : ∀ α, Fin (q α) → ℝ → ℝ} (hκ : ∀ α l, ContDiff ℝ ∞ (κ α l))
    (hκc : ∀ α l, HasCompactSupport (κ α l)) (hκ1 : ∀ α l, ∫ t, κ α l t = 1)
    (hκJ : ∀ α l, tsupport (κ α l) ⊆ (W α).J l) {ρ : ℝ → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ T ∈ tsupport ρ, |T - L| < ε) (hlong : ∀ T ∈ tsupport ρ, η ≤ T)
    (hfine : ∀ α, (W α).Fine η (tsupport ρ))
    {θ : (Fin (m + 1) → ℝ) → ℝ} (hθ : Sampling θ ρ η) {A : MarkedPoint m → ℝ}
    (hA : Selects v L K θ A) :
    ∃ g : ι → ℝ × ℝ → ℝ, (∀ α, ContDiff ℝ ∞ (g α) ∧ HasCompactSupport (g α) ∧
      tsupport (g α) ⊆ (W α).D ∧ HasCompactSupport (productLaw (g α) (κ α)) ∧
      tsupport (productLaw (g α) (κ α)) ⊆ (W α).stage 0 ∧
      (∀ F : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
        ∑ j, ∫ s, (θ s : ℂ) * F (s j) (∑ l, s l) = ∫ p : ℝ × ℝ, (g α p : ℂ) * F p.1 p.2) ∧
      ∀ T, ∫ a, a * g α (a, T) = T * ρ T) ∧
      ∀ w' : ∀ α, MarkedPoint (q α + 1) → ℝ,
        (∀ α, (X α).Realizes ε (productLaw (g α) (κ α)) (w' α)) →
          RapidDecay fun k => dirichletTrace B (fun z => A z * θ z.2) k -
            ∑ α, dirichletTrace B (w' α) k := by
  rcases (tsupport θ).eq_empty_or_nonempty with hempty | ⟨s₀, hs₀⟩
  · have hθ0 : θ = 0 := tsupport_eq_empty_iff.mp hempty
    subst hθ0
    have hP (α) : productLaw (0 : ℝ × ℝ → ℝ) (κ α) = 0 := by
      funext s
      simp [productLaw]
    have hF (F : ℝ → ℝ → ℂ) : ∑ j, ∫ s : Fin (m + 1) → ℝ,
        (((0 : (Fin (m + 1) → ℝ) → ℝ) s : ℝ) : ℂ) * F (s j) (∑ l, s l) =
          ∫ p : ℝ × ℝ, (((0 : ℝ × ℝ → ℝ) p : ℝ) : ℂ) * F p.1 p.2 := by simp
    refine ⟨fun _ => 0, fun α => ⟨contDiff_const, HasCompactSupport.zero, tsupport_zero_subset _,
      by rw [hP]; exact HasCompactSupport.zero, by rw [hP]; exact tsupport_zero_subset _,
      fun F _ => hF F,
      first_moment_of_law hθ hρc contDiff_const HasCompactSupport.zero fun F _ => hF F⟩,
      fun w' hw' => ?_⟩
    have h1 (α : ι) : RapidDecay fun k =>
        dirichletTrace B (0 : MarkedPoint (q α + 1) → ℝ) k - dirichletTrace B (w' α) k := by
      have h2 := hw' α
      rw [hP] at h2
      exact ((X α).realizes_zero ε).rapidDecay_sub forbidden hv B hiso h2
    have h0 (n : ℕ) (k : ℝ) : dirichletTrace B (0 : MarkedPoint n → ℝ) k = 0 := by
      simpa [dirichletTrace] using
        cyclicTrace_zero (m := n) (eigenModes B) (eigenFrequency B) k
    refine rapidDecay_of_eq (RapidDecay.sum Finset.univ fun α _ => h1 α) fun k => ?_
    have h3 : (fun z : MarkedPoint m => A z * (0 : (Fin (m + 1) → ℝ) → ℝ) z.2) = 0 := by
      funext z
      simp
    rw [h3, h0]
    simp [h0]
  · cases m with
    | zero =>
      have h1 := hθ.gap _ hs₀ 0
      have h2 := hlong _ (hθ.total _ hs₀)
      simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton] at h2
      exact absurd h1.2 (not_lt.mpr h2)
    | succ m =>
      have hcl (α : ι) (j : Fin (m + 2)) := (hfine α).clear hθ j
      have hcyc (α : ι) : Clear (W α).V (W α).D (tsupport (cycleLaw θ)) := fun s hs => by
        obtain ⟨j, _, h1⟩ := exists_mem_tsupport_of_sum _ _ hs
        exact hcl α j s h1
      have hC : ContDiff ℝ ∞ (cycleLaw θ) := ContDiff.sum fun j _ => contDiff_rotatedLaw hθ.smooth j
      have hCc : HasCompactSupport (cycleLaw θ) :=
        hasCompactSupport_sum _ _ fun j _ => hasCompactSupport_rotatedLaw hθ.compact j
      have hr (α : ι) : q α ≤ m := by
        refine (W α).le_of_clear (hcl α 0) ⟨s₀, ?_⟩
        have h1 : rotatedLaw θ 0 = θ := by
          funext s
          simp [rotatedLaw]
        rw [h1]
        exact hs₀
      have hsep' (α : ι) := (hsep α).mono (W α).V_subset
      choose u hu using fun α => (X α).exists_realizes (hsep' α) (hD α) hC hCc (hcyc α)
      choose g g1 g2 g3 g4 g5 g6 g7 using fun α => (X α).normal_form forbidden hv B hiso (W α)
        (hsep α) (hD α) (hκ α) (hκc α) (hκ1 α) (hκJ α) (hr α) hC hCc (hcyc α) (hu α)
      have g8 (α : ι) (F : ℝ → ℝ → ℂ) (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
          ∑ j, ∫ s, (θ s : ℂ) * F (s j) (∑ l, s l) = ∫ p : ℝ × ℝ, (g α p : ℂ) * F p.1 p.2 := by
        rw [← g6 α F hF, integral_cycleLaw hθ.smooth hθ.compact hF]
      refine ⟨g, fun α => ⟨g1 α, g2 α, g3 α, g4 α, g5 α, g8 α,
        first_moment_of_law hθ hρc (g1 α) (g2 α) (g8 α)⟩, fun w' hw' => ?_⟩
      have h1 := hX.rapidDecay_sub forbidden hv B hiso hθ hρ hA
        (fun α j => (X α).exists_realizes (hsep' α) (hD α) (contDiff_rotatedLaw hθ.smooth j)
          (hasCompactSupport_rotatedLaw hθ.compact j) (hcl α j)) hu
      refine rapidDecay_of_eq (h1.add (RapidDecay.sum Finset.univ fun α _ => g7 α _ (hw' α)))
        fun k => ?_
      rw [Finset.sum_sub_distrib]
      ring

end HearingTetrahedra.Wave.ImageEvaluation
