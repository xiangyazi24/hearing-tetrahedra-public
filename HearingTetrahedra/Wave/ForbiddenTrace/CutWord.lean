import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # The cyclic expansion of a word at a chosen cut and spare

A cyclic word is a finite family of operators, one per gap. Its mode series is
the basis trace of the composition starting after the spare gap. Restricting one
mode index to a chosen value inserts a rank one projection at that position. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace HearingTetrahedra.Wave.ForbiddenTrace.CutWord

/-- Products of one summable nonnegative function over a finite set of modes. -/
theorem prodModes {h : ℕ → ℝ} (h0 : ∀ q, 0 ≤ h q) (hs : Summable h) (n : ℕ) :
    Summable (fun x : Fin n → ℕ => ∏ l, h (x l)) ∧
      (∑' x : Fin n → ℕ, ∏ l, h (x l)) ≤ (∑' q, h q)^n := by
  classical
  have hle : ∀ T : Finset (Fin n → ℕ), ∑ x ∈ T, ∏ l, h (x l) ≤ (∑' q, h q)^n := by
    intro T
    let U : Fin n → Finset ℕ := fun l => T.image fun x => x l
    calc
      ∑ x ∈ T, ∏ l, h (x l) ≤ ∑ x ∈ Fintype.piFinset U, ∏ l, h (x l) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          exact Fintype.mem_piFinset.mpr fun l => Finset.mem_image_of_mem _ hx
        · exact fun x _ _ => Finset.prod_nonneg fun l _ => h0 _
      _ = ∏ l, ∑ q ∈ U l, h q := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _l : Fin n, ∑' q, h q :=
        Finset.prod_le_prod (fun l _ => Finset.sum_nonneg fun q _ => h0 q)
          (fun l _ => hs.sum_le_tsum _ fun q _ => h0 q)
      _ = _ := by simp
  have hsum : Summable (fun x : Fin n → ℕ => ∏ l, h (x l)) :=
    summable_of_sum_le (fun x => Finset.prod_nonneg fun l _ => h0 _) hle
  exact ⟨hsum, hsum.tsum_le_of_sum_le hle⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Composition of the first `n` operators, the first one acting first. -/
def path (S : ℕ → H →L[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => ContinuousLinearMap.id ℂ H
  | n+1 => (S n).comp (path S n)

omit [CompleteSpace H] in
theorem path_add (S : ℕ → H →L[ℂ] H) (a c : ℕ) :
    path S (a+c) = (path (fun l => S (a+l)) c).comp (path S a) := by
  induction c with
  | zero => exact (ContinuousLinearMap.id_comp _).symm
  | succ c ih =>
    change (S (a+c)).comp (path S (a+c)) = _
    rw [ih]
    rfl

omit [CompleteSpace H] in
theorem path_congr {S S' : ℕ → H →L[ℂ] H} {n : ℕ} (h : ∀ l < n, S l = S' l) :
    path S n = path S' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (S n).comp (path S n) = (S' n).comp (path S' n)
    rw [h n (Nat.lt_succ_self n), ih (fun l hl => h l (hl.trans (Nat.lt_succ_self n)))]

omit [CompleteSpace H] in
theorem norm_path_le {S : ℕ → H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M) (h : ∀ l, ‖S l‖ ≤ M) (n : ℕ) :
    ‖path S n‖ ≤ M^n := by
  induction n with
  | zero => simpa [path] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
  | succ n ih =>
    rw [pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h n) ih (norm_nonneg _) hM)

variable (b : HilbertBasis ℕ ℂ H)

/-- Product of the matrix elements along a mode word starting at `p`. -/
def amp (S : ℕ → H →L[ℂ] H) {n : ℕ} (p : ℕ) (x : Fin n → ℕ) : ℂ :=
  ∏ l : Fin n, ⟪b (x l), S l (b (Fin.cons (α := fun _ => ℕ) p x l.castSucc))⟫_ℂ

/-- The final mode of the word. -/
def terminal {n : ℕ} (p : ℕ) (x : Fin n → ℕ) : ℕ :=
  Fin.cons (α := fun _ => ℕ) p x (Fin.last n)

variable {S : ℕ → H →L[ℂ] H} {G : ℕ → ℝ}

omit [CompleteSpace H] in
private theorem norm_amp (hS : ∀ l p q, ‖⟪b q, S l (b p)⟫_ℂ‖ ≤ G q) {n : ℕ} (p : ℕ)
    (x : Fin n → ℕ) : ‖amp b S p x‖ ≤ ∏ l, G (x l) := by
  unfold amp
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => hS _ _ _)

omit [CompleteSpace H] in
private theorem amp_snoc {n : ℕ} (p q : ℕ) (x : Fin n → ℕ) :
    amp b S p (Fin.snoc (α := fun _ => ℕ) x q) =
      amp b S p x * ⟪b q, S n (b (terminal p x))⟫_ℂ := by
  unfold amp terminal
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last]

omit [CompleteSpace H] in
private theorem terminal_snoc {n : ℕ} (p q : ℕ) (x : Fin n → ℕ) :
    terminal p (Fin.snoc (α := fun _ => ℕ) x q) = q := by
  unfold terminal
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]

/-- The word applied to a basis vector, expanded over all intermediate modes. -/
theorem hasSum_path (hS : ∀ l p q, ‖⟪b q, S l (b p)⟫_ℂ‖ ≤ G q) (hG : ∀ q, 0 ≤ G q)
    (hs : Summable G) (n p : ℕ) :
    HasSum (fun x : Fin n → ℕ => amp b S p x • b (terminal p x)) (path S n (b p)) := by
  induction n with
  | zero =>
    have h : amp b S p (default : Fin 0 → ℕ) • b (terminal p (default : Fin 0 → ℕ)) =
        path S 0 (b p) := by
      simp [amp, terminal, path]
    rw [← h]
    exact hasSum_unique (fun x : Fin 0 → ℕ => amp b S p x • b (terminal p x))
  | succ n ih =>
    let F : (Fin n → ℕ) × ℕ → H := fun z =>
      (amp b S p z.1 * ⟪b z.2, S n (b (terminal p z.1))⟫_ℂ) • b z.2
    have hF : Summable F := by
      refine .of_norm_bounded (g := fun z : (Fin n → ℕ) × ℕ => (∏ l, G (z.1 l)) * G z.2)
        ((prodModes hG hs n).1.mul_of_nonneg hs
          (fun x => Finset.prod_nonneg fun l _ => hG _) hG) (fun z => ?_)
      simp only [F, norm_smul, norm_mul, b.orthonormal.norm_eq_one, mul_one]
      exact mul_le_mul (norm_amp b hS p z.1) (hS _ _ _) (norm_nonneg _)
        (Finset.prod_nonneg fun l _ => hG _)
    have hin (x : Fin n → ℕ) : HasSum (fun q => F (x, q))
        (S n (amp b S p x • b (terminal p x))) := by
      have h := (b.hasSum_repr (S n (b (terminal p x)))).const_smul (amp b S p x)
      rw [map_smul]
      refine h.congr_fun (fun q => ?_)
      simp only [F, b.repr_apply_apply, smul_smul]
    have h1 := hF.hasSum.prod_fiberwise hin
    have h2 : HasSum F (path S (n+1) (b p)) := by
      rw [show path S (n+1) (b p) = ∑' z, F z from (ih.mapL (S n)).unique h1]
      exact hF.hasSum
    let e : (Fin n → ℕ) × ℕ ≃ (Fin (n+1) → ℕ) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ℕ))
    refine e.hasSum_iff.mp (h2.congr_fun (fun z => ?_))
    change amp b S p (Fin.snoc (α := fun _ => ℕ) z.1 z.2) •
      b (terminal p (Fin.snoc (α := fun _ => ℕ) z.1 z.2)) = F z
    rw [amp_snoc, terminal_snoc]

variable {m : ℕ}

/-- The word read from the gap after the spare gap `t`. -/
def rotated (T : Fin (m+1) → H →L[ℂ] H) (t : Fin (m+1)) (l : ℕ) : H →L[ℂ] H :=
  T (t + Fin.ofNat (m+1) (l+1))

omit [CompleteSpace H] in
private theorem cyclic_product (T : Fin (m+1) → H →L[ℂ] H) (t : Fin (m+1)) (p : ℕ)
    (x : Fin m → ℕ) (ν : Fin (m+1) → ℕ)
    (hν : ∀ l, ν (t + l) = Fin.cons (α := fun _ => ℕ) p x l) :
    (∏ i, ⟪b (ν i), T i (b (ν (i-1)))⟫_ℂ) =
      amp b (rotated T t) p x * ⟪b p, rotated T t m (b (terminal p x))⟫_ℂ := by
  have hsucc (l : Fin m) : Fin.ofNat (m+1) ((l : ℕ)+1) = l.succ := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.succ_lt_succ l.isLt)]
  have hlast : Fin.ofNat (m+1) (m+1) = (0 : Fin (m+1)) := by
    apply Fin.ext
    simp [Fin.ofNat]
  have h0 : ν t = p := by simpa using hν 0
  rw [← Equiv.prod_comp ((Equiv.addRight (1 : Fin (m+1))).trans (Equiv.addLeft t))
    (fun i => ⟪b (ν i), T i (b (ν (i-1)))⟫_ℂ), Fin.prod_univ_castSucc]
  simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.coe_addLeft, ← add_assoc,
    add_sub_cancel_right]
  congr 1
  · unfold amp rotated
    refine Finset.prod_congr rfl (fun l _ => ?_)
    have h1 : t + l.castSucc + 1 = t + l.succ := by rw [add_assoc, Fin.coeSucc_eq_succ]
    rw [h1, hsucc, hν, hν, Fin.cons_succ]
  · have h1 : t + Fin.last m + 1 = t := by rw [add_assoc, Fin.last_add_one, add_zero]
    unfold rotated terminal
    rw [h1, hlast, add_zero, h0, hν]

/-- The cyclic mode series is the basis trace of the word opened at `t`. -/
theorem hasSum_cyclic {T : Fin (m+1) → H →L[ℂ] H}
    (hT : ∀ i p q, ‖⟪b q, T i (b p)⟫_ℂ‖ ≤ G q) (hG : ∀ q, 0 ≤ G q) (hs : Summable G)
    (t : Fin (m+1)) :
    HasSum (fun ν : Fin (m+1) → ℕ => ∏ i, ⟪b (ν i), T i (b (ν (i-1)))⟫_ℂ)
      (∑' p, ⟪b p, path (rotated T t) (m+1) (b p)⟫_ℂ) := by
  have hS : ∀ l p q, ‖⟪b q, rotated T t l (b p)⟫_ℂ‖ ≤ G q := fun l p q => hT _ p q
  let F : ℕ × (Fin m → ℕ) → ℂ := fun z =>
    amp b (rotated T t) z.1 z.2 * ⟪b z.1, rotated T t m (b (terminal z.1 z.2))⟫_ℂ
  have hmaj : Summable (fun z : ℕ × (Fin m → ℕ) => G z.1 * ∏ l, G (z.2 l)) :=
    Summable.mul_of_nonneg (f := G) (g := fun x : Fin m → ℕ => ∏ l, G (x l)) hs
      (prodModes hG hs m).1 hG (fun x => Finset.prod_nonneg fun l _ => hG _)
  have hF : Summable F := by
    refine Summable.of_norm_bounded (f := F) hmaj (fun z => ?_)
    simp only [F, norm_mul]
    rw [mul_comm (G z.1)]
    exact mul_le_mul (norm_amp b hS z.1 z.2) (hS _ _ _) (norm_nonneg _)
      (Finset.prod_nonneg fun l _ => hG _)
  have hin (p : ℕ) : HasSum (fun x => F (p, x))
      ⟪b p, path (rotated T t) (m+1) (b p)⟫_ℂ := by
    have h := (hasSum_path b hS hG hs m p).mapL ((innerSL ℂ (b p)).comp (rotated T t m))
    refine h.congr_fun (fun x => ?_)
    simp only [F, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, smul_eq_mul]
  have h1 := hF.hasSum.prod_fiberwise hin
  rw [h1.tsum_eq]
  let e : ℕ × (Fin m → ℕ) ≃ (Fin (m+1) → ℕ) :=
    (Fin.consEquiv (fun _ => ℕ)).trans (Equiv.arrowCongr (Equiv.addLeft t) (Equiv.refl ℕ))
  refine e.hasSum_iff.mp (hF.hasSum.congr_fun (fun z => ?_))
  have he (l : Fin (m+1)) : e z (t + l) = Fin.cons (α := fun _ => ℕ) z.1 z.2 l := by
    change Fin.cons (α := fun _ => ℕ) z.1 z.2 ((Equiv.addLeft t).symm (t+l)) = _
    rw [show (Equiv.addLeft t).symm (t+l) = l from (Equiv.addLeft t).symm_apply_apply l]
  exact cyclic_product b T t z.1 z.2 (e z) he

/-- Matrix entry of one rank one cut: diagonal if the cut is at the spare gap,
otherwise the two arcs between the cut and the spare. -/
def cutEntry (T : Fin (m+1) → H →L[ℂ] H) (A : H →L[ℂ] H) (t c : Fin (m+1)) (i p : ℕ) : ℂ :=
  if (c - t).val = 0 then
    (if i = p then ⟪b p, A (path (rotated T t) m (b p))⟫_ℂ else 0)
  else
    ⟪b i, path (rotated T t) (c - t).val (b p)⟫_ℂ *
      ⟪b p, A (path (fun l => rotated T t ((c - t).val + l)) (m - (c - t).val) (b i))⟫_ℂ

/-- The complementary word, independent of the position of the cut. -/
def complement (T : Fin (m+1) → H →L[ℂ] H) (A : H →L[ℂ] H) (t : Fin (m+1)) : H →L[ℂ] H :=
  A.comp (path (rotated T t) m)

/-- The fibre of the mode series with one mode index fixed at the cut. -/
theorem hasSum_fibre {T : Fin (m+1) → H →L[ℂ] H}
    (hT : ∀ i p q, ‖⟪b q, T i (b p)⟫_ℂ‖ ≤ G q) (hG : ∀ q, 0 ≤ G q) (hs : Summable G)
    (t c : Fin (m+1)) (A : H →L[ℂ] H) (g : ℕ → ℂ)
    (hD : ∀ p x, ⟪b p, T t x⟫_ℂ = g p * ⟪b p, A x⟫_ℂ) (i : ℕ) :
    HasSum (fun ν : Fin (m+1) → ℕ =>
        if ν c = i then ∏ j, ⟪b (ν j), T j (b (ν (j-1)))⟫_ℂ else 0)
      (∑' p, g p * cutEntry b T A t c i p) := by
  classical
  let P : H →L[ℂ] H := (innerSL ℂ (b i)).smulRight (b i)
  have hP (x : H) : P x = ⟪b i, x⟫_ℂ • b i := rfl
  let T' : Fin (m+1) → H →L[ℂ] H := fun j => if j = c then P.comp (T j) else T j
  have hel (j : Fin (m+1)) (p q : ℕ) :
      ⟪b q, T' j (b p)⟫_ℂ = if j = c ∧ q ≠ i then 0 else ⟪b q, T j (b p)⟫_ℂ := by
    by_cases hj : j = c
    · have hbq : ⟪b q, b i⟫_ℂ = if q = i then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal q i
      simp only [T', hj, if_true, ContinuousLinearMap.comp_apply, hP, inner_smul_right, hbq,
        true_and]
      by_cases hq : q = i
      · subst hq; simp
      · simp [hq]
    · simp [T', hj]
  have hT' : ∀ j p q, ‖⟪b q, T' j (b p)⟫_ℂ‖ ≤ G q := by
    intro j p q
    rw [hel]
    split
    · simpa using hG q
    · exact hT j p q
  have hprod (ν : Fin (m+1) → ℕ) :
      (∏ j, ⟪b (ν j), T' j (b (ν (j-1)))⟫_ℂ) =
        if ν c = i then ∏ j, ⟪b (ν j), T j (b (ν (j-1)))⟫_ℂ else 0 := by
    split
    · rename_i h
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [hel, if_neg]
      rintro ⟨rfl, hne⟩
      exact hne h
    · rename_i h
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      rw [hel, if_pos ⟨rfl, h⟩]
  refine HasSum.congr_fun ?_ (fun ν => (hprod ν).symm)
  have key := hasSum_cyclic b hT' hG hs t
  have htrace : (∑' p, ⟪b p, path (rotated T' t) (m+1) (b p)⟫_ℂ) =
      ∑' p, g p * cutEntry b T A t c i p := by
    set d : ℕ := (c - t).val with hd
    have hdm : d ≤ m := Nat.le_of_lt_succ (c - t).isLt
    have hpos (l : ℕ) (hl : l < m+1) :
        t + Fin.ofNat (m+1) (l+1) = c ↔ (l+1) % (m+1) = d := by
      rw [← eq_sub_iff_add_eq', Fin.ext_iff]
      rfl
    have hlastS : rotated T t m = T t := by
      unfold rotated
      rw [show Fin.ofNat (m+1) (m+1) = (0 : Fin (m+1)) from Fin.ext (by simp [Fin.ofNat]),
        add_zero]
    have hrot (l : ℕ) (hl : l < m+1) : rotated T' t l =
        if (l+1) % (m+1) = d then P.comp (rotated T t l) else rotated T t l := by
      unfold rotated
      simp only [T', hpos l hl]
    by_cases h0 : d = 0
    · have h1 : path (rotated T' t) m = path (rotated T t) m := by
        refine path_congr (fun l hl => ?_)
        rw [hrot l (hl.trans (Nat.lt_succ_self m)), if_neg]
        rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hl), h0]
        exact Nat.succ_ne_zero l
      have h2 : rotated T' t m = P.comp (T t) := by
        rw [hrot m (Nat.lt_succ_self m), if_pos (by rw [Nat.mod_self, h0]), hlastS]
      refine tsum_congr (fun p => ?_)
      change ⟪b p, rotated T' t m (path (rotated T' t) m (b p))⟫_ℂ = _
      rw [h1, h2, ContinuousLinearMap.comp_apply, hP, inner_smul_right]
      have hbp : ⟪b p, b i⟫_ℂ = if p = i then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal p i
      unfold cutEntry
      rw [← hd, if_pos h0, hbp]
      by_cases hp : p = i
      · subst hp
        rw [if_pos rfl, if_pos rfl, mul_one, hD]
      · rw [if_neg hp, if_neg (Ne.symm hp), mul_zero, mul_zero]
    · obtain ⟨e, he⟩ : ∃ e, d = e+1 := Nat.exists_eq_succ_of_ne_zero h0
      have h1 : path (rotated T' t) d = P.comp (path (rotated T t) d) := by
        have ha : path (rotated T' t) e = path (rotated T t) e := by
          refine path_congr (fun l hl => ?_)
          have hlm : l < m := by omega
          rw [hrot l (by omega), if_neg]
          rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hlm)]
          omega
        have hc : rotated T' t e = P.comp (rotated T t e) := by
          rw [hrot e (by omega), if_pos]
          rw [Nat.mod_eq_of_lt (by omega), he]
        rw [he]
        change (rotated T' t e).comp (path (rotated T' t) e) = _
        rw [ha, hc]
        rfl
      have h2 : path (fun l => rotated T' t (d+l)) (m+1-d) =
          path (fun l => rotated T t (d+l)) (m+1-d) := by
        refine path_congr (fun l hl => ?_)
        rw [hrot (d+l) (by omega), if_neg]
        intro hcon
        by_cases hlast : d+l = m
        · rw [hlast, Nat.mod_self] at hcon
          exact h0 hcon.symm
        · rw [Nat.mod_eq_of_lt (by omega)] at hcon
          omega
      have h3 : path (fun l => rotated T t (d+l)) (m+1-d) =
          (T t).comp (path (fun l => rotated T t (d+l)) (m-d)) := by
        rw [show m+1-d = (m-d)+1 by omega]
        change (rotated T t (d+(m-d))).comp _ = _
        rw [show d+(m-d) = m by omega, hlastS]
      have h4 : path (rotated T' t) (m+1) =
          ((T t).comp (path (fun l => rotated T t (d+l)) (m-d))).comp
            (P.comp (path (rotated T t) d)) := by
        have h := path_add (rotated T' t) d (m+1-d)
        rw [show d + (m+1-d) = m+1 by omega] at h
        rw [h, h2, h3, h1]
      refine tsum_congr (fun p => ?_)
      rw [h4]
      simp only [ContinuousLinearMap.comp_apply, hP, map_smul, inner_smul_right, hD]
      unfold cutEntry
      rw [← hd, if_neg h0]
      ring
  rw [htrace] at key
  exact key

/-- Resolution of the cut at each spare mode, with a uniform bound on the
partial absolute sums. -/
theorem cutEntry_resolution {T : Fin (m+1) → H →L[ℂ] H} {A : H →L[ℂ] H} {M : ℝ}
    (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) (hA : ‖A‖ ≤ 1) (t c : Fin (m+1)) (p : ℕ) :
    (∀ J, ∑ i ∈ Finset.range J, ‖cutEntry b T A t c i p‖ ≤ M^m) ∧
    HasSum (fun i => cutEntry b T A t c i p) ⟪b p, complement T A t (b p)⟫_ℂ := by
  classical
  have hS : ∀ l, ‖rotated T t l‖ ≤ M := fun l => hT _
  have hd : (c - t).val ≤ m := Nat.le_of_lt_succ (c - t).isLt
  have hunit (q : ℕ) : ‖b q‖ = 1 := b.orthonormal.norm_eq_one q
  by_cases h0 : (c - t).val = 0
  · have he (i : ℕ) : cutEntry b T A t c i p =
        if i = p then ⟪b p, complement T A t (b p)⟫_ℂ else 0 := by
      unfold cutEntry
      rw [if_pos h0]
      rfl
    have hbound : ‖⟪b p, complement T A t (b p)⟫_ℂ‖ ≤ M^m := by
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [hunit, one_mul]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hunit, mul_one]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa using mul_le_mul hA (norm_path_le hM hS m) (norm_nonneg _) zero_le_one
    constructor
    · intro J
      have hn (i : ℕ) : ‖cutEntry b T A t c i p‖ =
          if i = p then ‖⟪b p, complement T A t (b p)⟫_ℂ‖ else 0 := by
        rw [he]
        split <;> simp
      simp only [hn, Finset.sum_ite_eq']
      split
      · exact hbound
      · exact pow_nonneg hM m
    · simp only [he]
      exact hasSum_ite_eq p _
  · set d : ℕ := (c - t).val with hdd
    let W2 := path (rotated T t) d
    let W1 := A.comp (path (fun l => rotated T t (d + l)) (m - d))
    let x := ContinuousLinearMap.adjoint W1 (b p)
    let y := W2 (b p)
    have he (i : ℕ) : cutEntry b T A t c i p = ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ := by
      unfold cutEntry
      rw [← hdd, if_neg h0]
      simp only [x, ContinuousLinearMap.adjoint_inner_left]
      exact mul_comm _ _
    have hx : ‖x‖ ≤ M^(m-d) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hunit, mul_one, LinearIsometryEquiv.norm_map]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa using mul_le_mul hA (norm_path_le hM (fun l => hS (d+l)) (m-d))
        (norm_nonneg _) zero_le_one
    have hy : ‖y‖ ≤ M^d := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hunit, mul_one]
      exact norm_path_le hM hS d
    have hbessel (z : H) (J : ℕ) :
        Real.sqrt (∑ i ∈ Finset.range J, ‖⟪b i, z⟫_ℂ‖^2) ≤ ‖z‖ := by
      refine (Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le z)).trans ?_
      rw [Real.sqrt_sq (norm_nonneg _)]
    constructor
    · intro J
      have hn (i : ℕ) : ‖cutEntry b T A t c i p‖ = ‖⟪b i, x⟫_ℂ‖ * ‖⟪b i, y⟫_ℂ‖ := by
        rw [he, norm_mul, norm_inner_symm]
      simp only [hn]
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      have h := mul_le_mul ((hbessel x J).trans hx) ((hbessel y J).trans hy)
        (Real.sqrt_nonneg _) (pow_nonneg hM _)
      rwa [← pow_add, Nat.sub_add_cancel hd] at h
    · have h := b.hasSum_inner_mul_inner x y
      have hxy : ⟪x, y⟫_ℂ = ⟪b p, complement T A t (b p)⟫_ℂ := by
        have hsplit := path_add (rotated T t) d (m-d)
        rw [Nat.add_sub_cancel' hd] at hsplit
        simp only [x, ContinuousLinearMap.adjoint_inner_left, complement, hsplit]
        rfl
      rw [hxy] at h
      exact h.congr_fun he

omit [CompleteSpace H] in
theorem norm_complement_le {T : Fin (m+1) → H →L[ℂ] H} {A : H →L[ℂ] H} {M : ℝ}
    (hM : 0 ≤ M) (hT : ∀ i, ‖T i‖ ≤ M) (hA : ‖A‖ ≤ 1) (t : Fin (m+1)) :
    ‖complement T A t‖ ≤ M^m := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa using mul_le_mul hA (norm_path_le hM (fun l => hT _) m (S := rotated T t))
    (norm_nonneg _) zero_le_one

end HearingTetrahedra.Wave.ForbiddenTrace.CutWord
