import HearingTetrahedra.LowContactFormula.HalfOrder
import HearingTetrahedra.LowContactFormula.TriangleBall

/-!
# An order with three contacts

The odd part of an order with three contacts is the series over the configurations in which the gaps
at the contacts are long.  If one of the contacts has weight zero, it is half of this series.
-/

noncomputable section

open Finset MeasureTheory Module Filter
open scoped RealInnerProductSpace ENNReal

namespace HearingTetrahedra.LowContactFormula

open BridgeLaw BridgeGerm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A lattice law along a bijection of the indices. -/
theorem LatticeLaw.comp_equiv {J J' : Type*} {r : ℕ} {p : J → V} {e : Fin r → V} {d : ℕ}
    {κ C c b₀ : ℝ} (L : LatticeLaw p e d κ C c b₀) (E : J' ≃ J) :
    LatticeLaw (fun j => p (E j)) e d κ C c b₀ where
  density_pos := L.density_pos
  const_nonneg := L.const_nonneg
  rate_pos := L.rate_pos
  range_pos := L.range_pos
  summable b hb v := E.summable_iff.mpr (L.summable b hb v)
  law b hb hb0 v := by
    have h1 := L.law b hb hb0 v
    rw [← E.tsum_eq] at h1
    exact h1

variable {a : Fin (3 + 1) → V} {σ : Equiv.Perm (Fin 3)}

/-- The contacts of an order with three contacts: the cut `k`, a further point `f` of positive
weight, the third contact `g`, and the strict interior point `l₁`. -/
structure TripleContacts (B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k)
    (k f g l₁ : Fin (3 + 1)) : Prop where
  ne_kf : k ≠ f
  ne_kg : k ≠ g
  ne_fg : f ≠ g
  ne_kl : l₁ ≠ k
  ne_fl : l₁ ≠ f
  ne_gl : l₁ ≠ g
  cases : ∀ l, l = k ∨ l = f ∨ l = g ∨ l = l₁
  weight_k : 0 < B.weight k
  weight_f : 0 < B.weight f
  slack_g : B.slack g = 0
  weight_l : B.weight l₁ = 0
  slack_l : 0 < B.slack l₁
  gram_pos : 0 < gramMinor (cutDirection a σ k f) (cutDirection a σ k g)

variable {B : EnclosingBall fun k : Fin (3 + 1) => orderPoint a σ k} {k f g l₁ : Fin (3 + 1)}

/-- The frame of an order with three positive weights. -/
private theorem exists_full_frame (T : TripleContacts B k f g l₁) (hg : 0 < B.weight g)
    (hV : finrank ℝ V = 3) {e₀ : V} (he₀ : ‖e₀‖ = 1) (h₁ : ⟪e₀, cutDirection a σ k f⟫ = 0)
    (h₂ : ⟪e₀, cutDirection a σ k g⟫ = 0) : ∃ C c b₀ : ℝ, Nonempty (FreeFrame B k 2 ![e₀]
      (Real.pi / √(gramMinor (cutDirection a σ k f) (cutDirection a σ k g))) C c b₀) := by
  classical
  obtain ⟨e₁, he, h3, h4, h5, h6⟩ := exists_plane_frame hV T.gram_pos he₀ h₁ h₂
  set D := cutDirection a σ k f with hD
  set D' := cutDirection a σ k g with hD'
  have hs := Real.sqrt_pos.mpr T.gram_pos
  have hD0 : 0 < ‖D‖ := by
    refine (norm_nonneg _).lt_of_ne fun h => ?_
    rw [← h, zero_mul] at h5
    exact hs.ne h5
  obtain ⟨C, c, b₀, L⟩ := latticeLaw_plane (e := ![e₀]) (u := (‖D‖)⁻¹ • D) (u' := e₁)
    (fun v => by rw [Fin.sum_univ_one]; exact h6 v) (α := ‖D‖) (β := ⟪D', e₁⟫)
    (γ := ⟪(‖D‖)⁻¹ • D, D'⟫) (D := D) (D' := D') hD0.ne' h4.ne'
    (by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp) h3
    (fun c => by fin_cases c; exact h₁) rfl (real_inner_comm _ _)
    (fun c => by fin_cases c; exact h₂)
  rw [abs_of_pos hD0, abs_of_pos h4, h5] at L
  let G : Fin 2 → {l : Fin (3 + 1) // l ≠ k ∧ 0 < B.weight l} :=
    ![⟨g, T.ne_kg.symm, hg⟩, ⟨f, T.ne_kf.symm, T.weight_f⟩]
  have hG : Function.Bijective G := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val h).symm T.ne_fg
      · exact absurd (congrArg Subtype.val h) T.ne_fg
      · rfl
    · rintro ⟨l, hl1, hl2⟩
      rcases T.cases l with rfl | rfl | rfl | rfl
      · exact absurd rfl hl1
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact absurd T.weight_l hl2.ne'
  let gap := Equiv.ofBijective G hG
  refine ⟨C, c, b₀, ⟨{ gap := gap, dim := rfl, finrank_eq := hV, law := ?_, perp := ?_ }⟩⟩
  · have h7 := L.comp_equiv (finTwoArrowEquiv ℤ)
    refine cast (congrArg (fun p => LatticeLaw p ![e₀] 2 _ C c b₀) (funext fun h => ?_)) h7
    rw [Fin.sum_univ_two]
    rfl
  · intro i c
    fin_cases i <;> fin_cases c
    · exact h₂
    · exact h₁

omit [FiniteDimensional ℝ V] in
/-- The frame of an order with two positive weights. -/
private theorem exists_line_frame (T : TripleContacts B k f g l₁) (hg : B.weight g = 0)
    (hV : finrank ℝ V = 3) {e₀ e₁ : V} (h₁ : ⟪e₀, cutDirection a σ k f⟫ = 0)
    (h₃ : ⟪e₁, cutDirection a σ k f⟫ = 0) (hD : 0 < ‖cutDirection a σ k f‖)
    (h₆ : ∀ v : V, ‖v‖ ^ 2 = ⟪(‖cutDirection a σ k f‖)⁻¹ • cutDirection a σ k f, v⟫ ^ 2 +
      (⟪e₁, v⟫ ^ 2 + ⟪e₀, v⟫ ^ 2)) : ∃ C c b₀ : ℝ, Nonempty (FreeFrame B k 1 ![e₁, e₀]
        (√Real.pi / ‖cutDirection a σ k f‖) C c b₀) := by
  classical
  have hperp (c : Fin 2) : ⟪(![e₁, e₀] : Fin 2 → V) c, cutDirection a σ k f⟫ = 0 := by
    fin_cases c
    · exact h₃
    · exact h₁
  have L := (latticeLaw_line (e := ![e₁, e₀])
    (u := (‖cutDirection a σ k f‖)⁻¹ • cutDirection a σ k f) (α := ‖cutDirection a σ k f‖)
    (fun v => by rw [Fin.sum_univ_two]; exact h₆ v) hD.ne' (D := cutDirection a σ k f)
    (by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp) hperp).fin_one
  rw [abs_of_pos hD] at L
  refine ⟨4, Real.pi ^ 2 / ‖cutDirection a σ k f‖ ^ 2, Real.pi ^ 2 / ‖cutDirection a σ k f‖ ^ 2,
    ⟨{ gap := ?_, dim := rfl, finrank_eq := hV, law := ?_, perp := ?_ }⟩⟩
  · exact
      { toFun := fun _ => ⟨f, T.ne_kf.symm, T.weight_f⟩
        invFun := fun _ => 0
        left_inv := fun i => Subsingleton.elim _ _
        right_inv := by
          rintro ⟨l, hl1, hl2⟩
          rcases T.cases l with rfl | rfl | rfl | rfl
          · exact absurd rfl hl1
          · rfl
          · exact absurd hg hl2.ne'
          · exact absurd T.weight_l hl2.ne' }
  · exact L
  · exact fun _ c => hperp c

/-- **The odd part of an order with three contacts.** -/
theorem exists_triple_order_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) (T : TripleContacts B k f g l₁)
    (hV : finrank ℝ V = 3) {e₀ : V} (he₀ : ‖e₀‖ = 1) (h₁ : ⟪e₀, cutDirection a σ k f⟫ = 0)
    (h₂ : ⟪e₀, cutDirection a σ k g⟫ = 0) : ∃ E : ℕ → ℕ → ℝ, OffParity 1 E ∧
      ∀ J, ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
        |mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g -
          mesh N ^ 1 * ((if B.weight g = 0 then 1 / 2 else 1) *
            (Real.pi / √(gramMinor (cutDirection a σ k f) (cutDirection a σ k g))) *
              (orderSeries B k ![e₀] (longConfigs B g) m ((mesh N ^ 2 : ℝ) : ℂ)).re) - E m N| ≤
                Λ m * mesh N ^ (J + 1) := by
  have hzero (l) (hl : B.weight l = 0) (hl' : l ≠ g) : 0 < B.slack l := by
    rcases T.cases l with rfl | rfl | rfl | rfl
    · exact absurd hl T.weight_k.ne'
    · exact absurd hl T.weight_f.ne'
    · exact absurd rfl hl'
    · exact T.slack_l
  by_cases hg : B.weight g = 0
  · obtain ⟨e₁, he, h3, h4, h5, h6⟩ := exists_plane_frame hV T.gram_pos he₀ h₁ h₂
    have hs := Real.sqrt_pos.mpr T.gram_pos
    have hD : 0 < ‖cutDirection a σ k f‖ := by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h, zero_mul] at h5
      exact hs.ne h5
    obtain ⟨C, c, b₀, ⟨F⟩⟩ := exists_line_frame T hg hV h₁ h3 hD h6
    refine ⟨_, offParity_evenPart B k g he h4 (√Real.pi / ‖cutDirection a σ k f‖), fun J => ?_⟩
    obtain ⟨Λ, hΛ, h7⟩ := exists_half_order_error ha hb B T.weight_k T.ne_kg.symm hg T.slack_g
      hzero (e₁ := e₁) (ℓ := ⟪cutDirection a σ k g, e₁⟫) (he.1 0) F
        ((real_inner_comm _ _).trans h₂) rfl h4 J
    have h8 : √Real.pi / ‖cutDirection a σ k f‖ *
        (√Real.pi / (2 * ⟪cutDirection a σ k g, e₁⟫)) = 1 / 2 *
          (Real.pi / √(gramMinor (cutDirection a σ k f) (cutDirection a σ k g))) := by
      rw [← h5]
      have h9 := Real.mul_self_sqrt Real.pi_pos.le
      field_simp
      linarith
    refine ⟨Λ, hΛ, h7.mono fun m h7 N hN => ?_⟩
    have h9 := h7 N hN
    rw [h8] at h9
    rw [if_pos hg]
    exact h9
  · have hg' := B.weight_pos hg
    obtain ⟨C, c, b₀, ⟨F⟩⟩ := exists_full_frame T hg' hV he₀ h₁ h₂
    refine ⟨fun _ _ => 0, offParity_zero 1, fun J => ?_⟩
    obtain ⟨Λ, hΛ, h7⟩ := exists_order_error ha hb B T.weight_k (fun l hl => hzero l hl fun h =>
      hg (h ▸ hl)) F J
    refine ⟨Λ, hΛ, h7.mono fun m h7 N hN => ?_⟩
    rw [if_neg hg, one_mul, sub_zero, longConfigs_eq_configs hg']
    exact h7 N hN

/-- An order with two contacts has no odd part. -/
theorem exists_even_order_error (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin 3 => a j.succ) {κ C c b₀ : ℝ} {e : Fin 2 → V}
    (he : Orthonormal ℝ e) (hk : 0 < B.weight k) (hs : ∀ l, B.weight l = 0 → 0 < B.slack l)
    (F : FreeFrame B k 1 e κ C c b₀) : ∃ E : ℕ → ℕ → ℝ, OffParity 1 E ∧
      ∀ J, ∃ Λ : ℕ → ℝ, Moderate Λ ∧ ∀ᶠ m in atTop, ∀ N, InBlock J m N →
        |mesh N ^ 3 * ∑ g ∈ gapSet σ N, gapTerm a σ B.radius m N g - E m N| ≤
          Λ m * mesh N ^ (J + 1) :=
  ⟨_, offParity_orderSeries B k (truncated_configs B) he κ, exists_order_error ha hb B hk hs F⟩

end HearingTetrahedra.LowContactFormula
