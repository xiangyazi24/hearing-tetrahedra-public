import HearingTetrahedra.BridgeGerm.GoodGaps

/-!
# The expansion for one order

The normalized sum over the schedules in one order has an expansion in the mesh on dyadic ranges.  Good
gap vectors are grouped by their truncated gaps, and each group is a box sum for one configuration.  All
other gap vectors are exponentially small.
-/

noncomputable section

open Filter Finset Module
open scoped ENNReal RealInnerProductSpace

namespace HearingTetrahedra.BridgeGerm

open BridgeLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {a : Fin (n + 1) → V} {σ : Equiv.Perm (Fin n)}

omit [FiniteDimensional ℝ V] in
/-- The displacement directions are linearly independent. -/
theorem linearIndependent_cutDirection (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (k : Fin (n + 1)) :
    LinearIndependent ℝ fun l : {l // l ≠ k} => cutDirection a σ k l := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro y hy l
  let w : Fin (n + 1) → ℝ := fun l => if h : l ≠ k then y ⟨l, h⟩ else -∑ l, y l
  have hsub (f : Fin (n + 1) → V) : ∑ l, w l • f l = ∑ l : {l // l ≠ k}, y l • (f l - f k) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    have h1 : w k = -∑ l, y l := by simp [w]
    have h2 (l : {l // l ≠ k}) : w l = y l := by simp [w, l.2]
    simp only [h1, h2, smul_sub, sum_sub_distrib, ← sum_smul, neg_smul]
    abel
  have hw : ∑ l, w l = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    have h1 : w k = -∑ l, y l := by simp [w]
    have h2 (l : {l // l ≠ k}) : w l = y l := by simp [w, l.2]
    simp only [h1, h2, neg_add_cancel]
  have h1 : ∑ l, orderGap 0 (positions w σ) σ l • orderPoint a σ l = 0 := by
    simp only [orderGap_positions w σ hw]
    exact (hsub fun l => orderPoint a σ l).trans hy
  rw [sum_orderGap_smul ha, neg_eq_zero] at h1
  have h2 := Fintype.linearIndependent_iff.mp hb _ h1
  have h3 := orderGap_positions w σ hw l
  rw [show positions w σ = fun _ => 0 from funext h2] at h3
  have h4 : w l = y l := by simp [w, l.2]
  rw [← h4, ← h3, orderGap]
  have h5 (r : ℕ) : orderTime 0 (fun _ : Fin n => (0 : ℝ)) σ r = 0 := by
    cases r with
    | zero => rfl
    | succ r => simp [orderTime]
  rw [h5, h5, sub_zero]

omit [FiniteDimensional ℝ V] in
/-- A displacement controls the displacement of each gap. -/
theorem exists_displacement_bound (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ) (k : Fin (n + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (y : Fin (n + 1) → ℝ) (l : Fin (n + 1)), l ≠ k →
      κ * |y l| ≤ ‖∑ l, y l • cutDirection a σ k l‖ := by
  classical
  obtain ⟨K, hK, hL⟩ := (Fintype.linearCombination ℝ fun l : {l // l ≠ k} =>
    cutDirection a σ k l).exists_antilipschitzWith (by
      rw [LinearMap.ker_eq_bot]
      exact linearIndependent_iff_injective_fintypeLinearCombination.mp (linearIndependent_cutDirection ha hb k))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK', fun y l hl => ?_⟩
  have h1 := hL.le_mul_dist (fun l : {l // l ≠ k} => y l) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  have h2 : Fintype.linearCombination ℝ (fun l : {l // l ≠ k} => cutDirection a σ k l)
      (fun l : {l // l ≠ k} => y l) = ∑ l, y l • cutDirection a σ k l := by
    rw [Fintype.linearCombination_apply, Fintype.sum_eq_add_sum_subtype_ne _ k]
    simp [cutDirection]
  rw [h2] at h1
  have h3 := norm_le_pi_norm (fun l : {l // l ≠ k} => y l) ⟨l, hl⟩
  rw [Real.norm_eq_abs] at h3
  rw [inv_mul_le_iff₀ hK']
  exact h3.trans h1

/-- The normalized term of a gap vector. -/
def gapTerm (a : Fin (n + 1) → V) (σ : Equiv.Perm (Fin n)) (R : ℝ) (m N : ℕ)
    (g : Fin (n + 1) → ℕ) : ℝ :=
  Real.exp (-(N * R ^ 2)) * (cyclicTerm N (m ^ 2) a (Fin.cons 0 (gapPlaces σ g))).toReal

/-- The normalized terms are nonnegative. -/
theorem gapTerm_nonneg (R : ℝ) (m N : ℕ) (g : Fin (n + 1) → ℕ) : 0 ≤ gapTerm a σ R m N g :=
  mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- The crude bound for the normalized terms. -/
theorem exists_gapTerm_le (ha : ∑ i, a i = 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ : Equiv.Perm (Fin n)) (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k)
      (k : Fin (n + 1)) (R : ℝ) (m N : ℕ), 0 < N → ∀ g ∈ gapSet σ N,
        gapTerm a σ R m N g ≤ C * Real.exp (N * (B.radius ^ 2 - R ^ 2) -
          (∑ l, g l * B.slack l + ‖cutDisplacement B k N g‖ ^ 2)) := by
  borelize V
  obtain ⟨C, hC, h⟩ := exists_lintegral_prod_cell_le a
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun σ B k R m N hN g hg => ?_⟩
  obtain ⟨hsum, hadm⟩ := mem_gapSet.mp hg
  have hlt := ((sort_gapPlaces_iff σ hsum).mpr hadm).2
  have hle : cyclicTerm N (m ^ 2) a (Fin.cons 0 (gapPlaces σ g)) ≤
      C * ENNReal.ofReal (Real.exp (rate N a (Fin.cons 0 (gapPlaces σ g)))) := by
    refine (MeasureTheory.lintegral_mono fun ω => Finset.prod_le_prod' fun i _ =>
      cyclicRecord_le _ _ _ _).trans (h N _ fun i => ?_)
    exact Fin.cases hN hlt i
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    rate_gapPlaces ha B hN hsum, ← norm_sq_cutDisplacement B k hsum] at h1
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

omit [FiniteDimensional ℝ V] in
/-- Gap vectors that are not good give exponentially small terms. -/
theorem exists_not_good_le (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m N : ℕ, 2 ≤ m → IsLarge B m N → ∀ g : Fin (n + 1) → ℕ,
      ¬IsGood B k m N g →
        c * (m : ℝ) ^ 2 ≤ ∑ l, g l * B.slack l + ‖cutDisplacement B k N g‖ ^ 2 := by
  classical
  obtain ⟨κ, hκ, hbound⟩ := exists_displacement_bound (σ := σ) ha hb k
  obtain ⟨s, hs, hslack⟩ : ∃ s : ℝ, 0 < s ∧ ∀ l, B.slack l ≠ 0 → s ≤ B.slack l := by
    by_cases h : (univ.filter fun l => B.slack l ≠ 0).Nonempty
    · obtain ⟨l, hl, hmin⟩ := exists_min_image _ B.slack h
      exact ⟨B.slack l, lt_of_le_of_ne (B.slack_nonneg l) (mem_filter.mp hl).2.symm,
        fun i hi => hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩
    · exact ⟨1, one_pos, fun l hl => absurd ⟨l, mem_filter.mpr ⟨mem_univ l, hl⟩⟩ h⟩
  refine ⟨min s (κ ^ 2 / 4), lt_min hs (by positivity), fun m N hm hL g hg => ?_⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx := mesh_nonneg N
  have hslack0 (l : Fin (n + 1)) : 0 ≤ (g l : ℝ) * B.slack l :=
    mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)
  rw [IsGood] at hg
  push Not at hg
  obtain ⟨l, hlk, h1, h2⟩ := hg
  have hfar (h : (m : ℝ) - 1 ≤ |mesh N * (g l - N * B.weight l)|) :
      min s (κ ^ 2 / 4) * (m : ℝ) ^ 2 ≤ ∑ l, g l * B.slack l + ‖cutDisplacement B k N g‖ ^ 2 := by
    have h3 : κ * (m / 2) ≤ ‖cutDisplacement B k N g‖ :=
      (mul_le_mul_of_nonneg_left (by linarith) hκ.le).trans
        (hbound (fun l => mesh N * ((g l : ℝ) - N * B.weight l)) l hlk)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : min s (κ ^ 2 / 4) * (m : ℝ) ^ 2 ≤ κ ^ 2 / 4 * m ^ 2 := by
      gcongr
      exact min_le_right _ _
    have h6 : 0 ≤ ∑ l, (g l : ℝ) * B.slack l := sum_nonneg fun l _ => hslack0 l
    nlinarith
  by_cases hw : B.weight l = 0
  · have h3 := h1 hw
    have hlong : (behind B m l : ℕ) ≤ g l := by
      rw [behind, if_pos hw]
      omega
    by_cases hsl : B.slack l = 0
    · have h4 : ¬|mesh N * (g l - N * B.weight l - behind B m l)| ≤ m := fun h =>
        absurd hlong (not_le.mpr (h2 hsl h))
      apply hfar
      have h5 : |mesh N * (g l - N * B.weight l - behind B m l)| ≤
          |mesh N * (g l - N * B.weight l)| + mesh N * (m ^ 2 + 1) := by
        rw [mul_sub]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        congr 1
        rw [abs_of_nonneg (by positivity), behind, if_pos hw]
        push_cast
        rfl
      have h6 := hL.window_le
      linarith [not_le.mp h4]
    · have h4 := single_le_sum (f := fun l => (g l : ℝ) * B.slack l) (fun l _ => hslack0 l)
        (mem_univ l)
      have h5 : (m : ℝ) ^ 2 ≤ g l := by exact_mod_cast h3.le
      have h6 : min s (κ ^ 2 / 4) * (m : ℝ) ^ 2 ≤ g l * B.slack l := by
        rw [mul_comm]
        exact mul_le_mul h5 ((min_le_left _ _).trans (hslack l hsl)) (by positivity)
          (Nat.cast_nonneg _)
      have h7 := sq_nonneg ‖cutDisplacement B k N g‖
      beta_reduce at h4
      linarith
  · have hsl := B.slack_eq_zero (B.weight_pos hw)
    have h3 : behind B m l = 0 := if_neg hw
    have h4 : ¬|mesh N * (g l - N * B.weight l - behind B m l)| ≤ m := fun h => by
      have := h2 hsl h
      omega
    rw [h3, Nat.cast_zero, sub_zero] at h4
    exact hfar (by linarith [not_le.mp h4])

/-- The bounded displacement of a configuration. -/
def configShift (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℕ) : V :=
  ∑ l, if B.weight l = 0 then (c l : ℝ) • cutDirection a σ k l else 0

/-- The term of a good gap vector in terms of its configuration and its box point. -/
theorem gapTerm_eq_configValue (ha : ∑ i, a i = 0)
    {B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k} {k : Fin (n + 1)} {J m N : ℕ}
    (hL : IsLarge B m N) (hk : 0 < B.weight k) {c : Fin (n + 1) → ℕ} {d : ℕ}
    (e : Fin d ≃ freeGaps k m c) {g : Fin (n + 1) → ℕ} (hg : g ∈ goodFibre B k m N c) :
    gapTerm a σ B.radius m N g = Real.exp (-∑ l, c l * B.slack l) *
      configValue (m ^ 2) a (place σ k (m ^ 2) c) (cutDrift B k) (shortLength n (m ^ 2)) N
        (∑ i, (freeBox B (fun i => (e i : Fin (n + 1))) J m).point N
          (fun i => g (e i) - origin B m N (e i)) i • cutDirection a σ k (e i) +
            mesh N • configShift B k c) := by
  classical
  obtain ⟨hmem, hgood, htrunc⟩ : g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by
    simpa [goodFibre] using hg
  obtain ⟨hsum, hadm⟩ := mem_gapSet.mp hmem
  have hconf := htrunc ▸ hgood.isConfig hL hk hmem
  have hgk := hgood.window_lt hL hk hsum hk
  have hshort (l) (hlk : l ≠ k) (hl : c l ≠ m ^ 2 + 1) : g l = c l := by
    have h1 := congrFun htrunc l
    rw [truncate] at h1
    omega
  have hslack : ∑ l, (g l : ℝ) * B.slack l = ∑ l, (c l : ℝ) * B.slack l := by
    refine sum_congr rfl fun l _ => ?_
    by_cases hlk : l = k
    · rw [hlk, B.slack_eq_zero hk, mul_zero, mul_zero]
    · by_cases hl : c l = m ^ 2 + 1
      · have h1 := (hconf.2.2 l hlk).resolve_left fun h => by omega
        rw [h1.1, mul_zero, mul_zero]
      · rw [hshort l hlk hl]
  have hdisp : cutDisplacement B k N g = ∑ i, (freeBox B (fun i => (e i : Fin (n + 1))) J m).point N
      (fun i => g (e i) - origin B m N (e i)) i • cutDirection a σ k (e i) +
        mesh N • configShift B k c := by
    have h1 (i : Fin d) : (freeBox B (fun i => (e i : Fin (n + 1))) J m).point N
        (fun i => g (e i) - origin B m N (e i)) i =
          mesh N * (g (e i) - N * B.weight (e i) - behind B m (e i)) := by
      change mesh N * (((g (e i) - origin B m N (e i) : ℤ) : ℝ) + originShift B N (e i)) = _
      rw [sub_origin]
      push_cast
      rfl
    simp only [h1]
    rw [e.sum_comp fun l : freeGaps k m c => (mesh N * ((g l : ℝ) - N * B.weight l -
      behind B m l)) • cutDirection a σ k l, sum_coe_sort (freeGaps k m c) fun l =>
        (mesh N * ((g l : ℝ) - N * B.weight l - behind B m l)) • cutDirection a σ k l,
      freeGaps, sum_filter, configShift, smul_sum, ← sum_add_distrib, cutDisplacement]
    refine sum_congr rfl fun l _ => ?_
    by_cases hlk : l = k
    · subst hlk
      simp [cutDirection]
    · by_cases hl : c l = m ^ 2 + 1
      · rw [if_pos ⟨hlk, hl⟩]
        by_cases hw : B.weight l = 0
        · rw [if_pos hw, behind, if_pos hw, hl, smul_smul, ← add_smul]
          congr 1
          ring
        · rw [if_neg hw, behind, if_neg hw, smul_zero, add_zero, Nat.cast_zero, sub_zero]
      · have h2 := (hconf.2.2 l hlk).resolve_right fun h => hl h.2
        rw [if_neg fun h => hl h.2, if_pos h2.1, h2.1, mul_zero, sub_zero, zero_add, smul_smul,
          hshort l hlk hl]
  rw [gapTerm, cyclicTerm_gapPlaces ha B k (hL.shortLength_lt hk) hsum hgk
    ((sort_gapPlaces_iff σ hsum).mpr hadm).2, htrunc, hslack, hdisp]

/-- The number of free gaps is at most the number of gaps other than the cut one. -/
theorem card_freeGaps_le (k : Fin (n + 1)) (m : ℕ) (c : Fin (n + 1) → ℕ) : #(freeGaps k m c) ≤ n := by
  have h : freeGaps k m c ⊆ univ.erase k := fun l hl =>
    mem_erase.mpr ⟨(mem_filter.mp hl).2.1, mem_univ l⟩
  refine (card_le_card h).trans (le_of_eq ?_)
  rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- **The expansion for the good gap vectors with prescribed truncated gaps.** -/
theorem exists_blockApprox_goodFibre (ha : ∑ i, a i = 0)
    (hb : LinearIndependent ℝ fun j : Fin n => a j.succ)
    (B : EnclosingBall fun k : Fin (n + 1) => orderPoint a σ k) {k : Fin (n + 1)}
    (hk : 0 < B.weight k) (J : ℕ) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ ∀ m ≥ m₀,
      ∀ c : Fin (n + 1) → ℕ, (∀ l, c l ≤ m ^ 2 + 1) → BlockApprox J m (Λ m) fun N =>
        mesh N ^ n * ∑ g ∈ goodFibre B k m N c, gapTerm a σ B.radius m N g := by
  classical
  let A : ℕ → ℝ := fun m => (n + 1) * (m ^ 2 + 1)
  let D : ℝ := ∑ l, ‖cutDirection a σ k l‖
  let Q : ℕ → ℝ := fun m => (m ^ 2 + 1) * D
  have hsq : Moderate fun m => (m : ℝ) ^ 2 + 1 := (moderate_id.pow 2).add (moderate_const 1)
  have hA : Moderate A := (moderate_const _).mul hsq
  have hQ : Moderate Q := hsq.mul (moderate_const D)
  have hdir (s : Finset (Fin (n + 1))) : ∃ (Λ : ℕ → ℝ) (m₀ : ℕ), Moderate Λ ∧ (∀ m, 0 ≤ Λ m) ∧
      ∀ m ≥ m₀, k ∉ s → ∀ (K P : ℕ) (S : Fin (n + 1) → ℕ) (q : V)
        (b : BoxData (univ.filter fun i : Fin #s => B.weight (s.equivFin.symm i) = 0) J m),
        0 < P → (P : ℝ) ≤ A m → ‖q‖ ≤ Q m → BlockApprox J m (Λ m) fun N =>
          mesh N ^ #s * ∑ g ∈ b.points N, configValue K a S (cutDrift B k) P N
            (∑ i, b.point N g i • cutDirection a σ k (s.equivFin.symm i) + mesh N • q) := by
    by_cases hks : k ∈ s
    · exact ⟨0, 0, moderate_const 0, fun _ => le_rfl, fun _ _ h => absurd hks h⟩
    have hb' : LinearIndependent ℝ fun i : Fin #s => cutDirection a σ k (s.equivFin.symm i) :=
      (linearIndependent_cutDirection (σ := σ) ha hb k).comp
        (fun i => ⟨s.equivFin.symm i, fun h => hks (h ▸ (s.equivFin.symm i).2)⟩)
        fun i j h => s.equivFin.symm.injective (Subtype.ext (congrArg (fun x : {l // l ≠ k} => (x : Fin (n + 1))) h))
    obtain ⟨Λ, m₀, hΛ, h⟩ := exists_blockApprox_config a (cutDrift B k) hb'
      (univ.filter fun i : Fin #s => B.weight (s.equivFin.symm i) = 0) J hA hQ
    refine ⟨fun m => |Λ m|, m₀, ?_, fun _ => abs_nonneg _, fun m hm _ K P S q b hP hPA hq =>
      (h m hm K P S q b hP hPA hq).mono (le_abs_self _)⟩
    obtain ⟨C, r, hC, h1⟩ := hΛ
    exact ⟨C, r, hC, fun m => by rw [abs_abs]; exact h1 m⟩
  choose Λ m₀ hΛ hΛ0 h using hdir
  obtain ⟨m₁, hlarge⟩ := exists_isLarge B J
  refine ⟨fun m => (J + 2) ^ 2 * (1 * (1 * ∑ s, Λ s m)), max m₁ (univ.sup m₀),
    (moderate_const _).mul ((moderate_const 1).mul ((moderate_const 1).mul
      (moderate_sum _ fun s _ => hΛ s))), fun m hm c hc => ?_⟩
  have hsum0 : 0 ≤ ∑ s, Λ s m := sum_nonneg fun s _ => hΛ0 s m
  have hL := hlarge m ((le_max_left _ _).trans hm)
  by_cases hconf : IsConfig B k m c
  · let s := freeGaps k m c
    have hks : k ∉ s := fun hks => (mem_filter.mp hks).2.1 rfl
    have hP : 0 < shortLength n (m ^ 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hPA : ((shortLength n (m ^ 2) : ℕ) : ℝ) ≤ A m := by
      rw [shortLength]
      push_cast
      exact le_rfl
    have hq : ‖configShift B k c‖ ≤ Q m := by
      rw [configShift]
      refine (norm_sum_le _ _).trans ?_
      simp only [Q, D, mul_sum]
      refine sum_le_sum fun l _ => ?_
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have : (c l : ℝ) ≤ m ^ 2 + 1 := by exact_mod_cast hc l
        gcongr
      · rw [norm_zero]
        positivity
    have h1 := h s m ((Finset.le_sup (mem_univ s)).trans ((le_max_right _ _).trans hm)) hks (m ^ 2)
      (shortLength n (m ^ 2)) (place σ k (m ^ 2) c) (configShift B k c)
      (freeBox B (fun i => (s.equivFin.symm i : Fin (n + 1))) J m) hP hPA hq
    have h2 := (h1.mono (single_le_sum (f := fun s => Λ s m) (fun s _ => hΛ0 s m)
      (mem_univ s))).const_mul (Real.exp (-∑ l, c l * B.slack l))
    have h3 : |Real.exp (-∑ l, c l * B.slack l)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (B.slack_nonneg l)
    refine ((blockApprox_pow J m (n - #s)).mul (h2.mono (mul_le_mul_of_nonneg_right h3
      hsum0))).congr fun N hN => ?_
    have h4 := sum_goodFibre hN (hL N hN) hk hconf s.equivFin.symm fun h =>
      Real.exp (-∑ l, c l * B.slack l) * configValue (m ^ 2) a (place σ k (m ^ 2) c)
        (cutDrift B k) (shortLength n (m ^ 2)) N
          (∑ i, (freeBox B (fun i => (s.equivFin.symm i : Fin (n + 1))) J m).point N h i •
            cutDirection a σ k (s.equivFin.symm i) + mesh N • configShift B k c)
    rw [sum_congr rfl fun g hg => gapTerm_eq_configValue (J := J) ha (hL N hN) hk s.equivFin.symm hg,
      h4, ← mul_sum]
    have h5 : mesh N ^ n = mesh N ^ (n - #s) * mesh N ^ #s := by
      rw [← pow_add, Nat.sub_add_cancel (card_freeGaps_le k m c)]
    rw [h5]
    ring
  · refine ((blockApprox_const J m 0).mono (by rw [abs_zero]; positivity)).congr fun N hN => ?_
    rw [sum_eq_zero, mul_zero]
    intro g hg
    obtain ⟨h1, h2, h3⟩ : g ∈ gapSet σ N ∧ IsGood B k m N g ∧ truncate (m ^ 2) g = c := by
      simpa [goodFibre] using hg
    exact absurd (h3 ▸ h2.isConfig (hL N hN) hk h1) hconf

end HearingTetrahedra.BridgeGerm
