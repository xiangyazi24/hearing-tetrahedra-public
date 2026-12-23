import HearingTetrahedra.Wave.RowEvaluation.LinkLeadingTerm

/-!
# A front of plane waves along the chain

The kernel of the first gap is a superposition of plane waves with a smooth density. The gaps
between act on each plane wave by the chosen images. The base point reads an integral over the
closed directions.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

namespace LinkData

variable {r : ℕ} {D : LinkData r} {ν : Dir → Point} {M : Point × Dir → ℝ} {q : Dir → ℂ}

/-- The gaps between send the front to the base point. -/
theorem sentWave_edge (D : LinkData r) (τ l : ℝ) (z y : Point) :
    sentWave D.modes (D.test τ l) D.ap (edgeKernel ν M q l) z y =
      pathOp (r + 1) (fun j => (D.model j).modes (D.place j))
        (fun j => timeTest (D.lw j.castSucc.succ) l)
          (fun j y => (D.aperture j.castSucc.succ y : ℂ)) (dirWave ν M q l z) y *
            frontConst l := by
  have h1 : (fun j : Fin (r + 1) => D.modes j.castSucc.succ) =
      fun j => (D.model j).modes (D.place j) := funext D.modes_mid
  have h2 : (fun j : Fin (r + 1) => D.test τ l j.castSucc.succ) =
      fun j => timeTest (D.lw j.castSucc.succ) l := by
    funext j
    refine D.test_of_ne ?_ τ l
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last j).ne (Fin.succ_inj.mp h)
  rw [sentWave, h1, h2, ← pathOp_mul_const]
  congr 1
  funext y
  rw [edgeKernel, mul_comm]

/-- The front that arrives at the base point after the motion `G` with the sign `ς`. -/
def movedFront (ν : Dir → Point) (M : Point × Dir → ℝ) (q : Dir → ℂ) (G : Point ≃ᵃⁱ[ℝ] Point)
    (ς : ℂ) (l : ℝ) (x : Point × Point) : ℂ :=
  dirWave (pullDir G ν) (pullShift G ν M) q l x.1 x.2 * (ς * frontConst l)

/-- The gaps between send the front to the front moved by the chosen images. -/
theorem sends_edge (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) {K : Set Dir}
    (hqK : tsupport q ⊆ K) {g : (j : Fin (r + 1)) → (D.model j).images.Element}
    {a : Fin (r + 1) → ℝ} {δ : ℝ} (hpath : PassesPath D.model D.place g a D.base D.base ν M K
      (fun j => D.aperture j.castSucc.succ) δ) {G : Point ≃ᵃⁱ[ℝ] Point}
    (hG : ∀ y, pathMotion (r + 1) D.model D.place g y = G y)
    (h0 : ∀ y, D.aperture 0 y ≠ 0 → ‖y - D.base‖ ≤ δ)
    (h1 : ∀ y, D.aperture (Fin.last (r + 2)) y ≠ 0 → ‖y - D.base‖ ≤ δ)
    (hs : ∀ j : Fin (r + 1), ContDiff ℝ ∞ (D.lw j.castSucc.succ))
    (hlaw : ∀ j : Fin (r + 1), tsupport (D.lw j.castSucc.succ) ⊆ Metric.closedBall (a j) δ)
    (hone : ∀ j : Fin (r + 1), ∫ s, D.lw j.castSucc.succ s = 1) :
    D.Sends (edgeKernel ν M q) (movedFront ν M q G (pathSign D.model g)) := by
  intro N
  obtain ⟨C, hC, hp⟩ := hpath q hq hqc hqK (fun j => D.lw j.castSucc.succ) hs hlaw hone (N + 2)
  refine ⟨C, 1, hC, fun τ l hl z y hz hy => ?_⟩
  have hl0 : 0 < l := one_pos.trans_le hl
  have h2 := hp y z (h1 y hy) (h0 z hz) l hl
  have h3 : movedFront ν M q G (pathSign D.model g) l (z, y) = pathSign D.model g *
      dirWave ν M q l z (pathMotion (r + 1) D.model D.place g y) * frontConst l := by
    rw [hG, dirWave_pull, movedFront]
    ring
  rw [sentWave_edge, h3, ← sub_mul, norm_mul, mul_comm]
  refine (mul_le_mul (norm_frontConst_le l) h2 (norm_nonneg _) (sq_nonneg l)).trans_eq ?_
  rw [pow_add]
  field_simp

/-- The marks at the base point read the moved front. -/
theorem baseIntegral_movedFront (e : Point ≃ᵃⁱ[ℝ] Point) (c₀ : Point → ℝ) (c : Point → ℂ)
    (f : ℝ → ℝ) (p₀ p : Point) (κ : ℝ → ℂ) (G : Point ≃ᵃⁱ[ℝ] Point) (ς : ℂ) (k : ℝ) :
    baseIntegral e c₀ c f p₀ p κ k (movedFront ν M q G ς k) = (ς * frontConst k) *
      baseIntegral e c₀ c f p₀ p κ k
        (fun x => dirWave (pullDir G ν) (pullShift G ν M) q k x.1 x.2) := by
  rw [baseIntegral, baseIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  have h1 : (fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) *
      movedFront ν M q G ς k (z, y))) = fun y => c y * (((f ⟪z - p₀, p⟫ - f ⟪y - p₀, p⟫ : ℝ) : ℂ) *
        dirWave (pullDir G ν) (pullShift G ν M) q k z y) * (ς * frontConst k) := by
    funext y
    rw [movedFront]
    ring
  rw [h1, gapOp_mul_const]
  ring

/-- The bound at the base point for the moved front, from the bound for the front without sign and
constant. -/
theorem movedFront_moment {e : Point ≃ᵃⁱ[ℝ] Point} {c₀ : Point → ℝ} {c : Point → ℂ} {f : ℝ → ℝ}
    {p₀ p : Point} {G : Point ≃ᵃⁱ[ℝ] Point} {η : ℝ} {ℓ : ℝ → ℝ} {A : ℝ → ℂ}
    (hbase : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral e c₀ c f p₀ p κ k
          (fun x => dirWave (pullDir G ν) (pullShift G ν M) q k x.1 x.2) -
            ((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * ((∫ s : ℝ, (s : ℂ) * κ s) *
              ∫ u : ℝ, wave k (ℓ u) * A u)‖ ≤ C / k ^ N * ∫ s, ‖κ s‖) (ς : ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ → ℂ, Continuous κ →
      (∃ A, 0 ≤ A ∧ TestBound κ A) → tsupport κ ⊆ Icc (-η) η → ∀ k : ℝ, 1 ≤ k →
        ‖baseIntegral e c₀ c f p₀ p κ k (movedFront ν M q G ς k) -
          (∫ s : ℝ, (s : ℂ) * κ s) * ∫ u : ℝ, wave k (ℓ u) * (ς * A u)‖ ≤
            C / k ^ N * ∫ s, ‖κ s‖ := by
  obtain ⟨C, hC, h⟩ := hbase (N + 2)
  refine ⟨‖ς‖ * C, by positivity, fun κ hκ hb hs k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  have h2 := h κ hκ hb hs k hk
  let m : ℂ := ∫ s : ℝ, (s : ℂ) * κ s
  let I : ℂ := ∫ u : ℝ, wave k (ℓ u) * A u
  have h3 : ∫ u : ℝ, wave k (ℓ u) * (ς * A u) = ς * I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    ring
  have h4 : m * (ς * I) = ς * frontConst k * (((2 * Real.pi / k : ℝ) : ℂ) ^ 2 * (m * I)) := by
    rw [mul_assoc ς, ← mul_assoc (frontConst k), frontConst_mul k hk0.ne', one_mul]
    ring
  rw [baseIntegral_movedFront, h3]
  change ‖_ - m * (ς * I)‖ ≤ _
  rw [h4, ← mul_sub, norm_mul, norm_mul]
  have hJ : 0 ≤ ∫ s, ‖κ s‖ := integral_nonneg fun s => norm_nonneg _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_frontConst_le k) (norm_nonneg ς)) h2
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

end LinkData

end HearingTetrahedra.Wave.RowEvaluation
