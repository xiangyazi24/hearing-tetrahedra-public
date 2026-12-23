import HearingTetrahedra.Wave.RowEvaluation.LayerPath
import HearingTetrahedra.Wave.RowEvaluation.PoleSplit

/-!
# Transport of a front with a pole

The layers of a front with a pole pass a clear path uniformly in the distance from the pole.
Their number grows only like a power of the frequency if the last layer is at a distance of the
size of an inverse power of the frequency. The part nearer to the pole is negligible. Hence the
front passes the path up to every power of the frequency.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram HearingTetrahedra.Wave.PeriodicTrace

namespace HearingTetrahedra.Wave.RowEvaluation

/-- The composition of a finite sum of bounded functions. -/
theorem pathOp_sum {B M : ℝ} {r : ℕ} {F : Fin r → GapModes} {t : Fin r → ℝ → ℂ}
    {X : Fin r → Point → ℂ} (hP : PathBound F t X B M) {ι : Type*} (s : Finset ι)
    {h : ι → Point → ℂ} (hm : ∀ i, Measurable (h i)) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ i y, ‖h i y‖ ≤ H) (z : Point) :
    pathOp r F t X (fun y => ∑ i ∈ s, h i y) z = ∑ i ∈ s, pathOp r F t X (h i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := pathOp_mul_const F t X (fun _ => 0) 0 z
    simpa using h1
  | insert i s hi ih =>
    have h2 (y : Point) : ‖∑ i ∈ s, h i y‖ ≤ s.card * H := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hH i y).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.sum_insert hi]
    rw [pathOp_add hP (hm i) (Finset.measurable_fun_sum s fun i _ => hm i)
      (H := H + s.card * H) (by positivity)
      (fun y => (hH i y).trans (le_add_of_nonneg_right (by positivity)))
      (fun y => (h2 y).trans (le_add_of_nonneg_left hH0)), ih]

/-- A front with a pole is a measurable function of the earlier position. -/
theorem measurable_poleWave_right {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ}
    {q : ℝ × ℝ → ℂ} (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ n)
    (hq : ContDiff ℝ ∞ q) (k : ℝ) (z : Point) :
    Measurable fun y => poleWave τ ν M n q k z y := by
  have h1 := measurable_poleWave (τ := τ) hν hM hn hq k
  have h2 : Measurable (Prod.mk z : Point → Point × Point) := measurable_prodMk_left
  have h3 := h1.comp h2
  exact h3

/-- A front with a pole at a moved point. -/
theorem poleWave_pull (G : Point ≃ᵃⁱ[ℝ] Point) (τ : ℝ) (ν : Dir → Point) (M : Point × Dir → ℝ)
    (n : Dir → ℂ) (q : ℝ × ℝ → ℂ) (k : ℝ) (z y : Point) :
    poleWave τ ν M n q k z (G y) = poleWave τ (pullDir G ν) (pullShift G ν M) n q k z y := by
  unfold poleWave poleTerm
  rw [dirPhase_pull]

/-- A position that is frozen in the phase does not change the clearance of a path. -/
theorem PathClear.freeze {K : Set Dir} {R : ℝ} {z₁ : Point} : ∀ {r : ℕ} {W : Fin r → WaveModel}
    {e : Fin r → Point ≃ᵃⁱ[ℝ] Point} {g : (j : Fin r) → (W j).images.Element} {a : Fin r → ℝ}
    {x : Fin (r + 1) → Point} {ν : Dir → Point} {M : Point × Dir → ℝ},
      PathClear K R z₁ r W e g a x ν M → PathClear K R 0 r W e g a x ν fun x => M (z₁, x.2)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, h2, h3, h4, h5, PathClear.freeze h6⟩

variable {r : ℕ} {W : Fin (r + 1) → WaveModel} {e : Fin (r + 1) → Point ≃ᵃⁱ[ℝ] Point}
  {g : (j : Fin (r + 1)) → (W j).images.Element} {b : Fin (r + 1) → ℝ} {x₁ z₁ : Point}
  {τ : ℝ} {ν : Dir → Point} {M : Point × Dir → ℝ} {n : Dir → ℂ} {q : ℝ × ℝ → ℂ} {a : Dir} {ρ : ℝ}
  {c : Fin (r + 1) → Point → ℝ} {δ : ℝ}

/-- The layers and the wave over the hyperplane pass the path, with an error that is uniform in
the distance from the hyperplane. -/
private theorem exists_layers (hτ : τ = 1 ∨ τ = -1) (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hν2 : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 → ν d = ν d') (hn : ContDiff ℝ ∞ n)
    (hq : ContDiff ℝ ∞ q) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    (hsq : tsupport q ⊆ Metric.closedBall (a 0, a 1) ρ) (hρ : 0 < ρ)
    (hpath : LayerPath W e g b x₁ ν (layerPhase τ M) ({z₁} ×ˢ Icc 0 ρ) (poleBox a ρ) c δ)
    {χ : ℝ → ℝ} (hχ : LineCutoff χ) :
    ∃ (L : ℝ → ℝ → Point → Point → ℂ) (Q : ℝ → Point → Point → ℂ),
      (∀ k t z y, 0 < t → t ≤ ρ → ‖z - z₁‖ ≤ δ → L k t z y = ∫ d, poleTerm τ ν M n k z y d *
        ((χ (poleCoord τ d / t / 2) - χ (poleCoord τ d / t) : ℝ) : ℂ)) ∧
      (∀ k z y, ‖z - z₁‖ ≤ δ → Q k z y =
        ∫ p : ℝ × ℝ, wave k (dirPhase ν M y z (polePlane τ p)) * q p) ∧
      (∀ k t z, Continuous (L k t z)) ∧ (∀ k z, Continuous (Q k z)) ∧
      (∃ H : ℝ, 0 ≤ H ∧ ∀ k z y, (∀ t, ‖L k t z y‖ ≤ H) ∧ ‖Q k z y‖ ≤ H) ∧
      ∀ κ : Fin (r + 1) → ℝ → ℂ, (∀ j, ContDiff ℝ ∞ (κ j)) →
        (∀ j, tsupport (κ j) ⊆ Metric.closedBall (b j) δ) → (∀ j, ∫ s, κ j s = 1) →
          ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y z : Point, ‖y - x₁‖ ≤ δ → ‖z - z₁‖ ≤ δ →
            ∀ k : ℝ, 1 ≤ k → (∀ t, 0 < t → t ≤ ρ →
              ‖pathOp (r + 1) (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k)
                (fun j y => (c j y : ℂ)) (L k t z) y -
                  pathSign W g * L k t z (pathMotion (r + 1) W e g y)‖ ≤ D / k ^ N) ∧
              ‖pathOp (r + 1) (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k)
                (fun j y => (c j y : ℂ)) (Q k z) y -
                  pathSign W g * Q k z (pathMotion (r + 1) W e g y)‖ ≤ D / k ^ N := by
  let B₀ := max |δ| ρ + 1
  have hB₀ : 0 < B₀ := by positivity
  let β : ContDiffBump ((z₁, 0) : Point × ℝ) := ⟨B₀, B₀ + 1, hB₀, lt_add_one _⟩
  have hβ1 (z : Point) (t : ℝ) (hz : ‖z - z₁‖ ≤ δ) (h0 : 0 ≤ t) (h1 : t ≤ ρ) : β (z, t) = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact max_le (hz.trans ((le_abs_self _).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right zero_le_one)))) (h1.trans ((le_max_right _ _).trans
        (le_add_of_nonneg_right zero_le_one)))
  have hβs (p : Point × ℝ) (hp : β p ≠ 0) : p ∈ Metric.closedBall (z₁, (0 : ℝ)) (B₀ + 1) :=
    Metric.ball_subset_closedBall (β.support_eq ▸ mem_support.mpr hp)
  let θ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let θ : ℝ → ℝ := θ₀.normed volume
  have hθs (t : ℝ) (ht : 4 < |t|) : θ t = 0 := by
    by_contra h
    have h1 : t ∈ support θ := h
    rw [θ₀.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h1
    have h2 : |t| < 2 := h1
    linarith
  obtain ⟨n1, n2, n3⟩ := layerDensity_facts (τ := τ) hχ hn hs β.contDiff hβs
  obtain ⟨q1, q2, q3⟩ := planeDensity_facts hq hsq (θ := θ) θ₀.contDiff_normed hθs β.contDiff hβs
  have hM' := contDiff_layerPhase τ hM
  obtain ⟨c1, C₁, hC₁, b1⟩ := layerWave_facts hν hM' n1 n2
  obtain ⟨c2, C₂, hC₂, b2⟩ := layerWave_facts hν hM' q1 q2
  refine ⟨fun k t z => layerWave ν (layerPhase τ M) (layerDensity τ n χ β) k (z, t),
    fun k z => layerWave ν (layerPhase τ M) (planeDensity q θ β) k (z, 0),
    fun k t z y h0 h1 hz => layerWave_layer hτ hν2 χ h0 (hβ1 z t hz h0.le h1) k y,
    fun k z y hz => layerWave_plane hν2 q θ₀.integral_normed (hβ1 z 0 hz le_rfl hρ.le) k y,
    fun k t z => c1 k _, fun k z => c2 k _,
    ⟨C₁ + C₂, by positivity, fun k z y => ⟨fun t => (b1 k _ y).trans (le_add_of_nonneg_right hC₂),
      (b2 k _ y).trans (le_add_of_nonneg_left hC₁)⟩⟩, fun κ h1 h2 h3 N => ?_⟩
  obtain ⟨D₁, hD₁, e1⟩ := hpath _ n1 n2 n3 κ h1 h2 h3 N
  obtain ⟨D₂, hD₂, e2⟩ := hpath _ q1 q2 q3 κ h1 h2 h3 N
  have hnear (z : Point) (hz : ‖z - z₁‖ ≤ δ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ ρ) :
      ∃ p₁ ∈ ({z₁} ×ˢ Icc 0 ρ : Set (Point × ℝ)), ‖(z, t) - p₁‖ ≤ δ := by
    refine ⟨(z₁, t), ⟨rfl, h0, h1⟩, ?_⟩
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    exact max_le hz ((norm_nonneg _).trans hz)
  refine ⟨D₁ + D₂, by positivity, fun y z hy hz k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  refine ⟨fun t h0 h1 => (e1 y (z, t) hy (hnear z hz t h0.le h1) k hk).trans ?_,
    (e2 y (z, 0) hy (hnear z hz 0 le_rfl hρ.le) k hk).trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_right hD₂
  · gcongr
    exact le_add_of_nonneg_left hD₁

/-- A number of layers that brings the last one near the pole. -/
private theorem exists_depth {k : ℝ} (hk : 1 ≤ k) (P : ℕ) :
    ∃ J : ℕ, ((J : ℝ) + 2) ≤ 4 * k ^ P ∧ 1 / (2 : ℝ) ^ J ≤ 1 / k ^ P := by
  have h1 : 1 ≤ k ^ P := one_le_pow₀ hk
  refine ⟨⌈k ^ P⌉₊, ?_, ?_⟩
  · linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]
  · refine one_div_le_one_div_of_le (by positivity) ((Nat.le_ceil _).trans ?_)
    exact_mod_cast Nat.lt_two_pow_self.le

/-- The number of layers costs one power of the frequency. -/
private theorem layer_count_mul {k : ℝ} (hk : 0 < k) (D : ℝ) (N P : ℕ) :
    4 * k ^ P * (D / k ^ (N + P)) = 4 * D / k ^ N := by
  rw [pow_add]
  field_simp

/-- **A front with a pole passes a clear path.** -/
theorem exists_pole_transport (hW : ∀ j, (W j).ByImages) (hτ : τ = 1 ∨ τ = -1)
    (hν : ContDiff ℝ ∞ ν) (hM : ContDiff ℝ ∞ M)
    (hν2 : ∀ d d' : Dir, d 0 = d' 0 → d 1 = d' 1 → ν d = ν d') (hn : ContDiff ℝ ∞ n)
    (hq : ContDiff ℝ ∞ q) (ha : poleCoord τ a = 0) (hs : tsupport n ⊆ Metric.closedBall a ρ)
    (hsq : tsupport q ⊆ Metric.closedBall (a 0, a 1) ρ) (hρ : 0 < ρ)
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hcc : ∀ j, HasCompactSupport (c j))
    (hpath : LayerPath W e g b x₁ ν (layerPhase τ M) ({z₁} ×ˢ Icc 0 ρ) (poleBox a ρ) c δ)
    {G : Point ≃ᵃⁱ[ℝ] Point} (hG : ∀ y, pathMotion (r + 1) W e g y = G y)
    {κ : Fin (r + 1) → ℝ → ℂ} (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκs : ∀ j, tsupport (κ j) ⊆ Metric.closedBall (b j) δ) (hκ1 : ∀ j, ∫ s, κ j s = 1) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y z : Point, ‖y - x₁‖ ≤ δ → ‖z - z₁‖ ≤ δ → ∀ k : ℝ, 1 ≤ k →
      ‖pathOp (r + 1) (fun j => (W j).modes (e j)) (fun j => timeTest (κ j) k)
        (fun j y => (c j y : ℂ)) (poleWave τ ν M n q k z) y -
          pathSign W g * poleWave τ (pullDir G ν) (pullShift G ν M) n q k z y‖ ≤ D / k ^ N := by
  obtain ⟨χ, hχ⟩ := exists_lineCutoff
  obtain ⟨L, Q, hL, hQ, cL, cQ, ⟨H, hH, bH⟩, hstep⟩ := exists_layers hτ hν hM hν2 hn hq hs hsq hρ
    hpath hχ
  have hκc (j) : HasCompactSupport (κ j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκs j)
  obtain ⟨B, M₀, C, hC, hP⟩ := exists_image_path_bound hW e hκ hκc
    (c := fun j y => (c j y : ℂ)) (fun j => Complex.continuous_ofReal.comp (hc j).continuous)
      fun j => (hcc j).comp_left (g := Complex.ofReal) rfl
  obtain ⟨A₀, hA₀⟩ := (hcc 0).isCompact.isBounded.exists_norm_le
  let A := max A₀ (max (‖z₁‖ + δ) (‖G x₁‖ + δ))
  obtain ⟨E, hE, hnear⟩ := exists_nearPole_bound hτ hν hM hn ha hs hχ A
  let P := N + 6 * (r + 1) + 1
  obtain ⟨D, hD, hb⟩ := hstep κ hκ hκs hκ1 (N + P)
  refine ⟨C * (E * ρ) + 4 * D + E * ρ, by positivity, fun y z hy hz k hk => ?_⟩
  have hk0 : 0 < k := one_pos.trans_le hk
  obtain ⟨J, hJ1, hJ2⟩ := exists_depth hk P
  let ε := ρ / 2 ^ J
  have hε : 0 < ε := by positivity
  have hεk : E * k * ε ≤ E * ρ / k ^ (N + 6 * (r + 1)) := by
    have h1 : ε ≤ ρ * (1 / k ^ P) := by
      rw [show ε = ρ * (1 / 2 ^ J) by simp only [ε]; ring]
      gcongr
    calc _ ≤ E * k * (ρ * (1 / k ^ P)) := by gcongr
      _ = _ := by
          simp only [P]
          rw [pow_succ]
          field_simp
  let T : (Point → ℂ) → Point → ℂ := pathOp (r + 1) (fun j => (W j).modes (e j))
    (fun j => timeTest (κ j) k) fun j y => (c j y : ℂ)
  let ς := pathSign W g
  have hς : ‖ς‖ = 1 := by
    simp only [ς, pathSign, norm_prod, norm_imageSign, Finset.prod_const_one]
  let I := Finset.range (J + 1)
  let S : Point → ℂ := fun x => ∑ j ∈ I, L k (ρ / 2 ^ j) z x
  let u : Point → ℂ := fun x => S x + Q k z x
  have hsplit (x : Point) : poleWave τ ν M n q k z x = nearPole τ ν M n χ ε k z x + u x := by
    rw [poleWave_eq hτ hν hM hn ha hs hρ hχ q J hk z x]
    simp only [u, S]
    rw [hQ k z x hz]
    congr 2
    refine Finset.sum_congr rfl fun j _ => (hL k _ z x (by positivity) ?_ hz).symm
    exact div_le_self hρ.le (one_le_pow₀ one_le_two)
  have hzA : ‖z‖ ≤ A := by
    have h1 := norm_add_le (z - z₁) z₁
    rw [sub_add_cancel] at h1
    exact (h1.trans (by linarith)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdiff (x : Point) (hx : ‖x‖ ≤ A) : ‖poleWave τ ν M n q k z x - u x‖ ≤
      E * ρ / k ^ (N + 6 * (r + 1)) := by
    rw [hsplit, add_sub_cancel_right]
    exact (hnear k ε hk hε z x hzA hx).trans hεk
  have hSc : Continuous S := continuous_finsetSum _ fun j _ => cL k _ z
  have huc : Continuous u := hSc.add (cQ k z)
  have hSb (x : Point) : ‖S x‖ ≤ (J + 1) * H := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (bH k z x).1 _).trans_eq ?_)
    simp [I]
  have hub (x : Point) : ‖u x‖ ≤ (J + 1) * H + H :=
    (norm_add_le _ _).trans (add_le_add (hSb x) (bH k z x).2)
  have hpm : Measurable (poleWave τ ν M n q k z) := measurable_poleWave_right hν hM hn hq k z
  obtain ⟨hPk, hPC⟩ := hP k hk
  have hfirst : ‖T (poleWave τ ν M n q k z) y - T u y‖ ≤ C * (E * ρ) / k ^ N := by
    have h1 := norm_pathOp_sub_le hPk hpm huc.measurable hub
      (η := E * ρ / k ^ (N + 6 * (r + 1))) (by positivity) (fun x hx => hdiff x
        ((hA₀ x (subset_tsupport _ fun h => hx (by simp [h]))).trans (le_max_left _ _))) y
    refine h1.trans ((mul_le_mul_of_nonneg_right hPC (by positivity)).trans_eq ?_)
    rw [pow_add]
    field_simp
  have hsecond : ‖T u y - ς * u (G y)‖ ≤ 4 * D / k ^ N := by
    obtain ⟨h1, h2⟩ := hb y z hy hz k hk
    have h3 : T u y = ∑ j ∈ I, T (L k (ρ / 2 ^ j) z) y + T (Q k z) y := by
      simp only [T, u]
      rw [pathOp_add hPk hSc.measurable (cQ k z).measurable (H := (J + 1) * H + H) (by positivity)
        (fun x => (hSb x).trans (le_add_of_nonneg_right hH))
        (fun x => (bH k z x).2.trans (le_add_of_nonneg_left (by positivity)))]
      congr 1
      exact pathOp_sum hPk I (h := fun j => L k (ρ / 2 ^ j) z) (fun j => (cL k _ z).measurable) hH
        (fun j x => (bH k z x).1 _) y
    have h4 : T u y - ς * u (G y) = ∑ j ∈ I, (T (L k (ρ / 2 ^ j) z) y -
        ς * L k (ρ / 2 ^ j) z (G y)) + (T (Q k z) y - ς * Q k z (G y)) := by
      rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [u, S]
      ring
    have h5 : ‖∑ j ∈ I, (T (L k (ρ / 2 ^ j) z) y - ς * L k (ρ / 2 ^ j) z (G y))‖ ≤
        (J + 1) * (D / k ^ (N + P)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => D / k ^ (N + P))
        fun j _ => ?_).trans_eq (by simp [I]))
      rw [← hG]
      exact h1 _ (by positivity) (div_le_self hρ.le (one_le_pow₀ one_le_two))
    have h6 : ‖T (Q k z) y - ς * Q k z (G y)‖ ≤ D / k ^ (N + P) := by
      rw [← hG]
      exact h2
    rw [h4]
    calc _ ≤ (J + 1) * (D / k ^ (N + P)) + D / k ^ (N + P) :=
          (norm_add_le _ _).trans (add_le_add h5 h6)
      _ = (J + 2) * (D / k ^ (N + P)) := by ring
      _ ≤ 4 * k ^ P * (D / k ^ (N + P)) := by gcongr
      _ = _ := layer_count_mul hk0 D N P
  have hthird : ‖ς * u (G y) - ς * poleWave τ ν M n q k z (G y)‖ ≤ E * ρ / k ^ N := by
    have hGy : ‖G y‖ ≤ A := by
      have h1 := norm_add_le (G y - G x₁) (G x₁)
      rw [sub_add_cancel, ← dist_eq_norm, G.dist_map, dist_eq_norm] at h1
      exact (h1.trans (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [← mul_sub, norm_mul, hς, one_mul, norm_sub_rev]
    refine (hdiff _ hGy).trans ?_
    gcongr
    exact Nat.le_add_right _ _
  rw [← poleWave_pull]
  change ‖T _ y - ς * _‖ ≤ _
  rw [add_div, add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ς * u (G y)) _).trans (add_le_add ?_ hthird)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T u y) _).trans (add_le_add hfirst hsecond)

end HearingTetrahedra.Wave.RowEvaluation
