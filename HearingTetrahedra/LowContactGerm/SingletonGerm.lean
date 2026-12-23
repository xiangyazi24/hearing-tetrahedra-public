import HearingTetrahedra.LowContactGerm.PairGerm
import HearingTetrahedra.LowContactGerm.WallGeometry

/-!
# The germ at the first wall for a singleton diameter

The density opposite the singleton is even, so the pole along a nearest wall
appears at two opposite points of the first circle. The orientation of the
coordinate along the wall disappears in the symmetric part of the numerator.
-/

noncomputable section

namespace HearingTetrahedra.LowContactGerm

open HearingTetrahedra.HeatPairs (wedgeKernel wedgeKernel_neg)
open TetraGram CumulativeOrders ContactTypes LowContact Filter Set
open scoped RealInnerProductSpace Topology Real

variable {v : Face → Point} {σ : Equiv.Perm Face}

/-- The template of the wall of the face `σ (i + 1)`. -/
def singletonTemplate (v : Face → Point) (σ : Equiv.Perm Face) (i : Fin 3) : Template :=
  keyTemplate (singletonWallKey v (wallChart σ i))

/-- The bisector constant of the two faces opposite a wall. -/
def singletonConstant (v : Face → Point) (σ : Equiv.Perm Face) (i : Fin 3) : ℝ :=
  bisectorConstant (steps v (wallChart σ i 2)) (steps v (wallChart σ i 3))

/-- The complex numerator along a wall. -/
private def poleNumerator (v : Face → Point) (σ : Equiv.Perm Face) (ε : ℝ) (i : Fin 3) (t : ℂ) :
    ℂ :=
  wallWeight v (wallChart σ i) * wallFactor (singletonTemplate v σ i).nu (singletonConstant v σ i)
    ((singletonTemplate v σ i).offset + (ε * (singletonTemplate v σ i).scale : ℝ) * t)

private theorem poleNumerator_ofReal (ε : ℝ) (i : Fin 3) (t : ℝ) :
    poleNumerator v σ ε i t = (wallNumerator v (wallChart σ i) ε t : ℝ) := by
  unfold poleNumerator
  rw [show ((singletonTemplate v σ i).offset : ℂ) + (ε * (singletonTemplate v σ i).scale : ℝ) * t =
    (((singletonTemplate v σ i).offset + ε * (singletonTemplate v σ i).scale * t : ℝ) : ℂ) by
      push_cast; ring, wallFactor_ofReal, ← Complex.ofReal_mul]
  rfl

private theorem poleNumerator_analyticAt (ε : ℝ) {i : Fin 3}
    (h : (singletonTemplate v σ i).Admissible) : AnalyticAt ℂ (poleNumerator v σ ε i) 0 := by
  have ho : |(singletonTemplate v σ i).offset| < wedgePole (singletonTemplate v σ i).nu := by
    rw [abs_of_nonneg h.offset_nonneg]
    exact h.offset_lt
  have hf := wallFactor_analyticAt h.one_lt h.lt_two (singletonConstant v σ i) ho
  have l : AnalyticAt ℂ (fun t : ℂ => ((singletonTemplate v σ i).offset : ℂ) +
      (ε * (singletonTemplate v σ i).scale : ℝ) * t) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const.mul (AnalyticAt.comp
    (g := wallFactor (singletonTemplate v σ i).nu (singletonConstant v σ i)) (by simpa using hf) l)

/-- The symmetric part of the numerator is a wall profile. -/
private theorem poleNumerator_even {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i : Fin 3) (t : ℝ) :
    ((poleNumerator v σ ε i t).re + (poleNumerator v σ ε i (-t)).re) / 2 =
      wallWeight v (wallChart σ i) *
        (singletonConstant v σ i - (singletonTemplate v σ i).realProfile t) := by
  rw [← Complex.ofReal_neg, poleNumerator_ofReal, poleNumerator_ofReal, Complex.ofReal_re,
    Complex.ofReal_re]
  change (wallWeight v (wallChart σ i) * (singletonConstant v σ i - wedgeKernel
      (singletonTemplate v σ i).nu ((singletonTemplate v σ i).offset +
        ε * (singletonTemplate v σ i).scale * t)) +
    wallWeight v (wallChart σ i) * (singletonConstant v σ i - wedgeKernel
      (singletonTemplate v σ i).nu ((singletonTemplate v σ i).offset +
        ε * (singletonTemplate v σ i).scale * -t))) / 2 = _
  unfold Template.realProfile
  have e := wedgeKernel_neg (singletonTemplate v σ i).nu
    ((singletonTemplate v σ i).scale * t - (singletonTemplate v σ i).offset)
  rw [← e]
  rcases hε with rfl | rfl
  · ring_nf
  · ring_nf

/-- The points of tangency: the nearest walls, on both sides. -/
abbrev SingletonTangency (v : Face → Point) (σ : Equiv.Perm Face) (d : ℝ) : Type :=
  {i : Fin 3 // wallDistance v σ i = d} × Bool

open Classical in
/-- The numerator of the first singular term for a singleton diameter. -/
def singletonNumerator (v : Face → Point) (σ : Equiv.Perm Face) (d t : ℝ) : ℝ :=
  ∑ i : SingletonTangency v σ d, wallWeight v (wallChart σ i.1) *
    (singletonConstant v σ i.1 - (singletonTemplate v σ i.1).realProfile t)

/-- The value of a density at a point of a circle. -/
def densityCircle (H : ℂ × ℂ → ℂ) (w θ : ℝ) : ℂ := H (w * Real.cos θ, w * Real.sin θ)

/-- The density near one of the two points of tangency of a nearest wall. -/
private theorem density_pole {H : ℂ × ℂ → ℂ} {α ε : Fin 3 → ℝ} (S : SingletonDensity v σ H α ε)
    {d : ℝ} (hd : 0 < d) {i : Fin 3} (hi : wallDistance v σ i = d)
    (hmin : ∀ j, d ≤ wallDistance v σ j) {s β θ₀ : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : Real.cos (α i) = s * Real.cos β) (hn : Real.sin (α i) = s * Real.sin β)
    (hθ : Real.cos (θ₀ - β) = 1) :
    ∃ T, Tame T d θ₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝[<] d ×ˢ 𝓝 θ₀, densityCircle H p.1 p.2 =
      poleNumerator v σ (ε i) i (p.1 * Real.sin (p.2 - β)) / (d - p.1 * Real.cos (p.2 - β)) +
        T p.1 p.2 := by
  obtain ⟨g, hg, eg⟩ := S.pole i (by rw [hi]; exact hmin)
  rw [hi] at hg eg
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h0 : Real.sin (θ₀ - β) = 0 := by
    have := Real.sin_sq_add_cos_sq (θ₀ - β)
    rw [hθ] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have c0 : Real.cos θ₀ = Real.cos β := by
    rw [show θ₀ = θ₀ - β + β by ring, Real.cos_add, hθ, h0]
    ring
  have s0 : Real.sin θ₀ = Real.sin β := by
    rw [show θ₀ = θ₀ - β + β by ring, Real.sin_add, hθ, h0]
    ring
  refine ⟨fun w θ => g (s * w * Real.cos θ, s * w * Real.sin θ),
    tame_comp (g := g) (Φ := fun w θ => ((s : ℂ) * w * Real.cos θ, (s : ℂ) * w * Real.sin θ))
      ?_ (by fun_prop) (fun θ => by fun_prop), ?_⟩
  · convert hg using 2
    · rw [hc, c0]; push_cast; ring
    · rw [hn, s0]; push_cast; ring
  · have hlim : Tendsto (fun p : ℝ × ℝ => (s * p.1 * Real.cos p.2, s * p.1 * Real.sin p.2))
        (𝓝[<] d ×ˢ 𝓝 θ₀) (𝓝 (d * Real.cos (α i), d * Real.sin (α i))) := by
      have h1 : Continuous fun p : ℝ × ℝ => (s * p.1 * Real.cos p.2, s * p.1 * Real.sin p.2) := by
        fun_prop
      have h2 := h1.tendsto (d, θ₀)
      rw [nhds_prod_eq] at h2
      have h3 := h2.mono_left (Filter.prod_mono_left (𝓝 θ₀) (nhdsWithin_le_nhds (s := Iio d)))
      convert h3 using 2
      dsimp only
      rw [hc, hn, c0, s0]
      ext <;> ring
    have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝[<] d ×ˢ 𝓝 θ₀, 0 < p.1 ∧ p.1 < d := by
      have h1 : ∀ᶠ w in 𝓝[<] d, 0 < w ∧ w < d := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hd)] with w h1 h2
        exact ⟨h2, h1⟩
      exact (tendsto_fst (f := 𝓝[<] d) (g := 𝓝 θ₀)).eventually h1
    filter_upwards [hlim.eventually eg, hlt] with p q1 q2
    have e1 : s * p.1 * Real.cos p.2 * Real.cos (α i) + s * p.1 * Real.sin p.2 * Real.sin (α i) =
        p.1 * Real.cos (p.2 - β) := by
      rw [hc, hn, Real.cos_sub]
      linear_combination p.1 * (Real.cos p.2 * Real.cos β + Real.sin p.2 * Real.sin β) * hss
    have e2 : s * p.1 * Real.sin p.2 * Real.cos (α i) - s * p.1 * Real.cos p.2 * Real.sin (α i) =
        p.1 * Real.sin (p.2 - β) := by
      rw [hc, hn, Real.sin_sub]
      linear_combination p.1 * (Real.sin p.2 * Real.cos β - Real.cos p.2 * Real.sin β) * hss
    rw [e1, e2] at q1
    have q3 := q1 (by nlinarith [Real.cos_le_one (p.2 - β)])
    have e3 : densityCircle H p.1 p.2 =
        H ((s * p.1 * Real.cos p.2 : ℝ), (s * p.1 * Real.sin p.2 : ℝ)) := by
      unfold densityCircle
      rcases hs with rfl | rfl
      · push_cast
        simp only [one_mul]
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← S.even]
        congr 2 <;> push_cast <;> ring
    rw [e3, q3, ← Complex.ofReal_mul p.1 (Real.sin (p.2 - β)), poleNumerator_ofReal]
    push_cast
    rfl

/-- The weight of a wall is positive. -/
theorem wallWeight_pos (hv : AffineIndependent ℝ v) (τ : Equiv.Perm Face) :
    0 < wallWeight v τ := by
  have h1 := Real.sqrt_pos.mpr (minor_steps_pos hv (τ.injective.ne (by decide : (0 : Face) ≠ 1)))
  have h2 := Real.sqrt_pos.mpr (minor_steps_pos hv (τ.injective.ne (by decide : (2 : Face) ≠ 3)))
  have h3 := norm_pos_iff.mpr (steps_ne_zero hv (τ 1))
  exact div_pos (mul_pos (pow_pos h3 2) h2) h1

/-- **The germ at the first wall for a singleton diameter.** -/
theorem singleton_hasWallGerm (hv : AffineIndependent ℝ v) {R : ℝ} {c : ℕ → ℝ} {d : ℝ}
    (hd : 0 < d) {i₀ : Fin 3} (hi₀ : wallDistance v σ i₀ = d)
    (hmin : ∀ j, d ≤ wallDistance v σ j)
    (hdot : ∀ i, wallDistance v σ i = d →
      0 < ⟪steps v (wallChart σ i 2), steps v (wallChart σ i 3)⟫ ∧
        (singletonTemplate v σ i).Admissible)
    {H : ℂ × ℂ → ℂ} {α ε : Fin 3 → ℝ} (S : SingletonDensity v σ H α ε)
    (hmean : MeanGerm R c (densityMean H)) :
    HasWallGerm R c d (densityMean H 0) (singletonNumerator v σ d) := by
  classical
  let β : SingletonTangency v σ d → ℝ := fun i => α i.1 + if i.2 then π else 0
  let s : SingletonTangency v σ d → ℝ := fun i => if i.2 then -1 else 1
  have hs (i) : s i = 1 ∨ s i = -1 := by
    rcases i with ⟨i, _ | _⟩ <;> simp [s]
  have hc (i) : Real.cos (α i.1) = s i * Real.cos (β i) := by
    rcases i with ⟨i, _ | _⟩ <;> simp [s, β, Real.cos_add_pi]
  have hn (i) : Real.sin (α i.1) = s i * Real.sin (β i) := by
    rcases i with ⟨i, _ | _⟩ <;> simp [s, β, Real.sin_add_pi]
  have inner_eq (w θ : ℝ) (i : Fin 3) : w * Real.cos θ * Real.cos (α i) +
      w * Real.sin θ * Real.sin (α i) = w * Real.cos (θ - α i) := by
    rw [Real.cos_sub]
    ring
  have inside (w₀ θ₀ : ℝ) (h : ∀ i, |w₀ * Real.cos (θ₀ - α i)| < wallDistance v σ i)
      (l : Filter (ℝ × ℝ)) :
      ∃ T, Tame T w₀ θ₀ ∧ ∀ᶠ p in l, densityCircle H p.1 p.2 = T p.1 p.2 := by
    refine ⟨_, tame_comp (g := H) (Φ := fun w θ => (w * Real.cos θ, w * Real.sin θ)) ?_
      (by fun_prop) fun θ => by fun_prop, Eventually.of_forall fun _ => rfl⟩
    have := S.analytic (w₀ * Real.cos θ₀) (w₀ * Real.sin θ₀) fun i => by
      rw [inner_eq]; exact h i
    simpa using this
  change HasWallGerm R c d (circleMean (densityCircle H) 0) _
  refine hasWallGerm_of_poles hd hmean (fun w θ => ?_) (fun w θ => ?_) β
    (fun i => poleNumerator v σ (ε i.1) i.1)
    (fun i => poleNumerator_analyticAt _ (hdot i.1 i.1.2).2) ?_
    (fun i θ₀ hθ => density_pole S hd i.1.2 hmin (hs i) (hc i) (hn i) hθ) ?_ ?_ ?_ ?_
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [Real.cos_sub_pi, Real.sin_sub_pi]
    congr 2 <;> push_cast <;> ring
  · -- Distinct points of tangency have distinct directions.
    rintro ⟨i, a⟩ ⟨j, b⟩ hij h
    by_cases e : i = j
    · subst e
      cases a <;> cases b <;> simp [β] at hij h
      · linarith
      · linarith
    · have h0 : Real.sin (β (i, a) - β (j, b)) = 0 := by
        have := Real.sin_sq_add_cos_sq (β (i, a) - β (j, b))
        rw [h] at this
        exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
      refine S.transverse i.1 j.1 (fun h' => e (Subtype.ext h')) ?_
      rw [Real.sin_sub] at h0 ⊢
      have a1 := hc (i, a)
      have a2 := hn (i, a)
      have a3 := hc (j, b)
      have a4 := hn (j, b)
      dsimp only at a1 a2 a3 a4
      rw [a1, a2, a3, a4]
      linear_combination s (i, a) * s (j, b) * h0
  · intro θ₀ hθ
    refine inside d θ₀ (fun i => ?_) _
    rw [abs_mul, abs_of_pos hd]
    rcases (hmin i).lt_or_eq with hlt | heq
    · nlinarith [Real.abs_cos_le_one (θ₀ - α i), abs_nonneg (Real.cos (θ₀ - α i))]
    · rw [← heq]
      have a1 := hθ ⟨⟨i, heq.symm⟩, false⟩
      have a2 := hθ ⟨⟨i, heq.symm⟩, true⟩
      simp only [β, Bool.false_eq_true, if_false, if_true, add_zero] at a1 a2
      rw [← sub_sub, Real.cos_sub_pi] at a2
      have : |Real.cos (θ₀ - α i)| < 1 := by
        refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun h => ?_
        rcases abs_cases (Real.cos (θ₀ - α i)) with ⟨h', -⟩ | ⟨h', -⟩
        · exact a1 (h'.symm.trans h)
        · exact a2 (h'.symm.trans h)
      nlinarith
  · intro w₀ hw₀ θ₀
    have hw : |w₀| < d := abs_lt.mpr hw₀
    refine inside w₀ θ₀ (fun i => ?_) _
    rw [abs_mul]
    nlinarith [Real.abs_cos_le_one (θ₀ - α i), abs_nonneg (Real.cos (θ₀ - α i)), abs_nonneg w₀,
      hmin i]
  · refine Eventually.of_forall fun t => ?_
    unfold singletonNumerator
    refine Finset.sum_congr (by congr) fun i _ => ?_
    exact (poleNumerator_even (S.sign i.1) i.1 t).symm
  · unfold singletonNumerator
    refine (Finset.sum_pos (fun i _ => ?_) ⟨⟨⟨i₀, hi₀⟩, true⟩, Finset.mem_univ _⟩).ne'
    obtain ⟨p, A⟩ := hdot i.1 i.1.2
    have ho : |(singletonTemplate v σ i.1).offset| < wedgePole (singletonTemplate v σ i.1).nu := by
      rw [abs_of_nonneg A.offset_nonneg]
      exact A.offset_lt
    have a := wedgeKernel_neg_of_abs_lt A.one_lt A.lt_two ho
    have hΓ : 0 < singletonConstant v σ i.1 := bisectorConstant_pos p
      (steps_angle_mem hv ((wallChart σ i.1).injective.ne (by decide : (2 : Face) ≠ 3))).1
    refine mul_pos (wallWeight_pos hv _) (sub_pos.mpr (lt_trans ?_ hΓ))
    unfold Template.realProfile
    rw [mul_zero, zero_add, zero_sub, wedgeKernel_neg]
    linarith

end HearingTetrahedra.LowContactGerm
