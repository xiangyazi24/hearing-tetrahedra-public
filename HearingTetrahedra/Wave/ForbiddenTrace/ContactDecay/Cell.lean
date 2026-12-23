import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Buffers
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Frame
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.Geometry
import HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay.HalfWave
import HearingTetrahedra.Wave.ForbiddenTrace.CutBox.ContactCells

/-! # The complementary estimate at a contact tuple with a turn

Two adjacent gaps with a nonzero turn give decay of every order for the word formed by
their three marks. All other factors of the complementary word are bounded. -/

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.FourFacePaths

namespace HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay

open PeriodicTrace LocalModel CutBox CutWord
open ForbiddenArc

section Words

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- The complementary word of the gap after an adjacent pair ends with the three marks and
the two half waves of the pair. -/
theorem complement_pair (V M : Fin (n + 2 + 1) → H →L[ℂ] H) (j : Fin (n + 2 + 1)) :
    complement (fun i => (V i).comp (M i)) (M (j + 1 + 1)) (j + 1 + 1) =
      ((M (j + 1 + 1)).comp ((V (j + 1)).comp ((M (j + 1)).comp ((V j).comp (M j))))).comp
        (path (rotated (fun i => (V i).comp (M i)) (j + 1 + 1)) n) := by
  have hsucc (l : ℕ) : Fin.ofNat (n + 2 + 1) (l + 1) = Fin.ofNat (n + 2 + 1) l + 1 := by
    apply Fin.ext
    simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  have h0 : Fin.ofNat (n + 2 + 1) (n + 2 + 1) = 0 := by
    apply Fin.ext
    simp [Fin.ofNat]
  have h1 : Fin.ofNat (n + 2 + 1) (n + 1 + 1) + 1 = 0 := by rw [← hsucc, h0]
  have h2 : Fin.ofNat (n + 2 + 1) (n + 1) + 1 + 1 = 0 := by rw [← hsucc, h1]
  have e1 : j + 1 + 1 + Fin.ofNat (n + 2 + 1) (n + 1 + 1) = j + 1 := by
    have h : j + 1 + 1 + Fin.ofNat (n + 2 + 1) (n + 1 + 1) =
        j + 1 + (Fin.ofNat (n + 2 + 1) (n + 1 + 1) + 1) := by abel
    exact h.trans ((congrArg (j + 1 + ·) h1).trans (add_zero _))
  have e2 : j + 1 + 1 + Fin.ofNat (n + 2 + 1) (n + 1) = j := by
    have h : j + 1 + 1 + Fin.ofNat (n + 2 + 1) (n + 1) =
        j + (Fin.ofNat (n + 2 + 1) (n + 1) + 1 + 1) := by abel
    exact h.trans ((congrArg (j + ·) h2).trans (add_zero _))
  set S := rotated (fun i => (V i).comp (M i)) (j + 1 + 1) with hS
  have s1 : S (n + 1) = (V (j + 1)).comp (M (j + 1)) := by
    rw [hS, rotated, e1]
  have s2 : S n = (V j).comp (M j) := by
    rw [hS, rotated, e2]
  change (M (j + 1 + 1)).comp ((S (n + 1)).comp ((S n).comp (path S n))) = _
  rw [s1, s2]
  rfl

end Words

variable {U : Opens Point} (B : DirichletEigenbasis U) {n : ℕ}

/-- The half waves of a box are bounded by the constant of the box. -/
theorem norm_halfWave_le {o : BoxCoord n → ℝ} (β : Buffers o) (j : Fin (n + 1)) (c σ : ℝ) :
    ‖diagMultiplier B.basis (spareSymbol B (window 0 jointTest_zero o β j) c σ)‖ ≤
      wordBound 0 jointTest_zero o β := by
  have hb (i : Fin (n + 1)) : 0 ≤ angularBound (window 0 jointTest_zero o β i) 0 0 :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay _ 0 0)
  refine (norm_diagMultiplier_le _ _).trans (ciSup_le fun p => ?_)
  rw [spareSymbol_apply]
  have h := angularWindow_decay (window 0 jointTest_zero o β j) 0 (c + σ * Real.sqrt (B.value p))
  rw [pow_zero, one_mul] at h
  exact h.trans ((Finset.single_le_sum
    (f := fun j => angularBound (window 0 jointTest_zero o β j) 0 0) (fun i _ => hb i)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

/-- The oscillating delay factor is the window at the shifted frequency. -/
theorem delayTest_mod {o : BoxCoord n → ℝ} (β : Buffers o) (q : BoxCoord n → ℤ)
    (j : Fin (n + 1)) (k t : ℝ) :
    (delayTest β q j).mod k t =
      Complex.exp (Complex.I * (((k + 2 * Real.pi * q (Sum.inr j)) * t : ℝ) : ℂ)) *
        window 0 jointTest_zero o β j t := by
  rw [TimeTest.mod_apply]
  change Complex.exp (Complex.I * (k * t)) * ((β.val (Sum.inr j) t : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * q (Sum.inr j) * t : ℝ) : ℂ))) =
    Complex.exp (Complex.I * (((k + 2 * Real.pi * q (Sum.inr j)) * t : ℝ) : ℂ)) *
      (β.val (Sum.inr j) t : ℂ)
  have e : Complex.exp (Complex.I * (((k + 2 * Real.pi * q (Sum.inr j)) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (k * t)) *
        Complex.exp (Complex.I * ((2 * Real.pi * q (Sum.inr j) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- The opposite half waves of all modes, with one constant. -/
theorem exists_opposite_bound {o : BoxCoord n → ℝ} (β : Buffers o) (N : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (k : ℝ), 0 < k → ∀ (q : BoxCoord n → ℤ) (j : Fin (n + 1)),
      ‖diagMultiplier B.basis (spareSymbol B (window 0 jointTest_zero o β j)
        (k + 2 * Real.pi * q (Sum.inr j)) 1)‖ ≤ E * (1 + ‖integerFrequency q‖) ^ N / k ^ N := by
  have hb (i : Fin (n + 1)) : 0 ≤ angularBound (window 0 jointTest_zero o β i) 0 N :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (angularWindow_decay _ N 0)
  have hsum : 0 ≤ ∑ i : Fin (n + 1), angularBound (window 0 jointTest_zero o β i) 0 N :=
    Finset.sum_nonneg fun i _ => hb i
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨(1 + 2 * Real.pi) ^ N *
    ∑ i : Fin (n + 1), angularBound (window 0 jointTest_zero o β i) 0 N,
    mul_nonneg (by positivity) hsum, fun k hk q j => ?_⟩
  rw [le_div_iff₀ (pow_pos hk N)]
  refine (norm_opposite_le B _ hk.le N).trans ?_
  set X := ‖integerFrequency q‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h1 : 1 + |2 * Real.pi * q (Sum.inr j)| ≤ (1 + 2 * Real.pi) * (1 + X) := by
    rw [abs_mul, abs_of_pos hπ]
    have h2 := mul_le_mul_of_nonneg_left (abs_le_norm_integerFrequency q (Sum.inr j)) hπ.le
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 N
  have h3 : angularBound (window 0 jointTest_zero o β j) 0 N ≤
      ∑ i : Fin (n + 1), angularBound (window 0 jointTest_zero o β i) 0 N :=
    Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ j)
  refine (mul_le_mul h2 h3 (hb j) (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow]
  ring

/-- The three marks of a pair of gaps with a turn, in every order. -/
theorem exists_pair_bound (hU : Bornology.IsBounded (U : Set Point)) (z : MarkedPoint (n + 2))
    (j : Fin (n + 2 + 1)) {W : Quadratic} {a : Weight} (ha : W.Agrees a U)
    (hW : W.Preserves U (z.1 (j + 1)) (z.2 j + z.2 (j + 1))) (h₁ : 0 < z.2 j)
    (h₂ : 0 < z.2 (j + 1))
    (ht : z.2 j * (W.value (z.1 (j + 1 + 1)) - W.value (z.1 (j + 1))) -
      z.2 (j + 1) * (W.value (z.1 (j + 1)) - W.value (z.1 j)) -
      W.square * (z.2 j * z.2 (j + 1) * (z.2 j + z.2 (j + 1))) ≠ 0) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord (n + 2) → ℝ) (β : Buffers o), SmallBuffers β z δ →
      ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ q : BoxCoord (n + 2) → ℤ,
        ‖(markOp (U := U) 0 jointTest_zero o β q (j + 1 + 1)).comp
          ((diagMultiplier B.basis (gapSymbol B 0 jointTest_zero o β q k (j + 1))).comp
            ((markOp 0 jointTest_zero o β q (j + 1)).comp
              ((diagMultiplier B.basis (gapSymbol B 0 jointTest_zero o β q k j)).comp
                (markOp 0 jointTest_zero o β q j))))‖ * k ^ N ≤
          C * (1 + ‖integerFrequency q‖) ^ p := by
  obtain ⟨F, f0, f1, f2, g1, g2, hsd, hturn, hη⟩ := exists_frame ha (z.1 j) (z.1 (j + 1))
    (z.1 (j + 1 + 1)) (z.2 j) (z.2 (j + 1)) (d := min (z.2 j) (z.2 (j + 1)) / 4)
    (by positivity) ht
  have hs := F.s_pos
  have s1 : 4 * F.s ≤ z.2 j := by linarith [min_le_left (z.2 j) (z.2 (j + 1))]
  have s2 : 4 * F.s ≤ z.2 (j + 1) := by linarith [min_le_right (z.2 j) (z.2 (j + 1))]
  have hτ : ∀ τ ∈ ({F.τ₁, F.τ₂} : Set ℝ), |τ| + F.s < z.2 j + z.2 (j + 1) - 2 * F.s := by
    rw [g1, g2]
    rintro τ (rfl | rfl)
    · rw [abs_of_pos h₁]
      linarith
    · rw [abs_of_pos h₂]
      linarith
  rw [← f1] at hW
  obtain ⟨K, hK0, hK⟩ := F.exists_decay B hU hW ha (by linarith) hτ hturn hη (N + 2)
  refine ⟨F.s / 2, by positivity, fun o β hβ => ?_⟩
  have hδ0 : 0 < F.s / 2 := by positivity
  have hδ : 2 * (F.s / 2) ≤ F.s := by linarith
  have hδ' : F.s / 2 ≤ F.s := by linarith
  obtain ⟨A, hA0, hA⟩ := exists_factor_reg β z hs (N + 2 + 1)
  obtain ⟨E, hE0, hE⟩ := exists_opposite_bound B β N
  let b := wordBound 0 jointTest_zero o β
  have hb0 : 0 ≤ b := wordBound_nonneg 0 jointTest_zero o β
  let r : ℝ := ((N + 2 : ℕ) + 1) / F.s
  have hr : 0 ≤ r := by positivity
  let Q : ℝ := (1 + r) * (1 + r)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨(N + 2 + 1) * 5, 128 * K * Q * A ^ 5 + 3 * b * E, by positivity, fun k hk q => ?_⟩
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  set Y := 1 + ‖integerFrequency q‖ with hY
  have hY1 : 1 ≤ Y := le_add_of_nonneg_right (norm_nonneg _)
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  set D := A * Y ^ (N + 2 + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have reg (i : BoxCoord (n + 2)) := hA q i
  -- the time functions
  have time (i : Fin (n + 2 + 1)) :
      TimeClass (z.2 i) F.s (N + 2) ((1 + r) * D) (delayTest β q i) ∧
        TimeClass (z.2 i) F.s (N + 2) ((1 + r) * D) (delayTest β q i).der := by
    have h1 : TimeClass (z.2 i) F.s (N + 2 + 1) D (delayTest β q i) :=
      delayTest_class hβ hδ' i (reg _)
    exact ⟨(h1.mono_order (Nat.le_succ _)).mono (le_mul_of_one_le_left hD0 (by linarith)),
      (h1.der hs).mono (mul_le_mul_of_nonneg_right (by linarith) hD0)⟩
  -- the marks
  let c : Fin (n + 2 + 1) → Point → ℂ := site 0 jointTest_zero o β q
  have cd (i) : ContDiff ℝ ∞ (c i) := contDiff_site 0 jointTest_zero o β q i
  have cs (i) : HasCompactSupport (c i) := hasCompactSupport_site hβ hδ0 q i
  have cb (i) (x) : ‖c i x‖ ≤ 1 := norm_site_le 0 jointTest_zero o β q i x
  have ct (i) : tsupport (c i) ⊆ closedBall (z.1 i) F.s := tsupport_site_subset hβ hδ0 hδ q i
  let S : Fin (n + 2 + 1) → Physical U →L[ℂ] Physical U := fun i =>
    (dirichletForm B hU).sinWave ((delayTest β q i).mod k).der
  let P : Fin (n + 2 + 1) → Physical U →L[ℂ] Physical U := fun i =>
    diagMultiplier B.basis (spareSymbol B (window 0 jointTest_zero o β i)
      (k + 2 * Real.pi * q (Sum.inr i)) 1)
  set K' := 4 * k ^ 2 * (K / k ^ (N + 2)) * (Q * D ^ 5) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hT := norm_three_marks_le (S₁ := S j) (S₂ := S (j + 1)) hK'0 (cd j) (cd (j + 1))
    (cd (j + 1 + 1)) (cs j) (cs (j + 1)) (cs (j + 1 + 1)) (cb j) (cb (j + 1)) (cb (j + 1 + 1))
    (ct j) (ct (j + 1 + 1)) fun m hm A₄ A₅ g h hg hh => by
      have hm' : MarkClass (z.1 (j + 1)) F.s (N + 2) (D ^ 3) m := by
        have h1 := site_class hs hβ hδ0 hδ reg (j + 1) m hm
        exact h1.mono_order (Nat.le_succ _)
      have d : F.Data (N + 2) ((1 + r) * D) ((1 + r) * D) (D ^ 3) A₄ A₅ (delayTest β q j)
          (delayTest β q (j + 1)) m g h :=
        ⟨by rw [g1]; exact (time j).1, by rw [g2]; exact (time (j + 1)).1, by rw [f1]; exact hm',
          by rw [f2]; exact hg, by rw [f0]; exact hh⟩
      have h1 := Frame.norm_derived_word_le hK d (by rw [g1]; exact (time j).2)
        (by rw [g2]; exact (time (j + 1)).2) hk
      refine le_trans h1 (le_of_eq ?_)
      rw [hK']
      simp only [Q]
      ring
  have hp (i : Fin (n + 2 + 1)) : ‖P i‖ ≤ E * Y ^ N / k ^ N := hE k hk0 q i
  have hgap (i : Fin (n + 2 + 1)) :
      diagMultiplier B.basis (gapSymbol B 0 jointTest_zero o β q k i) = (-2 : ℂ) • S i - P i :=
    add_halfWaves B hU _ _ _ (delayTest_mod β q i k)
  have key := norm_three_marks_halfWaves_le (b := b) (ε := E * Y ^ N / k ^ N) hb0 (by positivity)
    (hgap j) (hgap (j + 1)) (norm_halfWave_le B β j _ _) (norm_halfWave_le B β (j + 1) _ _)
    (hp j) (hp (j + 1)) (norm_halfWave_le B β (j + 1) _ _)
    (norm_markOp_le (U := U) 0 jointTest_zero o β q j)
    (norm_markOp_le 0 jointTest_zero o β q (j + 1))
    (norm_markOp_le 0 jointTest_zero o β q (j + 1 + 1)) hT
  refine (mul_le_mul_of_nonneg_right key (by positivity)).trans ?_
  have e1 : (4 * (8 * K') + 3 * b * (E * Y ^ N / k ^ N)) * k ^ N =
      128 * K * Q * D ^ 5 + 3 * b * E * Y ^ N := by
    rw [hK', pow_add k N 2]
    field_simp
    ring
  have e2 : D ^ 5 = A ^ 5 * Y ^ ((N + 2 + 1) * 5) := by rw [hD, mul_pow, ← pow_mul]
  have e3 : Y ^ N ≤ Y ^ ((N + 2 + 1) * 5) := pow_le_pow_right₀ hY1 (by omega)
  have e4 : 0 ≤ 3 * b * E := by positivity
  rw [e1, e2]
  generalize Y ^ ((N + 2 + 1) * 5) = V at e3 ⊢
  have e5 := mul_le_mul_of_nonneg_left e3 e4
  linarith

/-- The complementary bound for a pair of gaps with a turn. -/
theorem exists_complementBound_of_turn (hU : Bornology.IsBounded (U : Set Point))
    (z : MarkedPoint (n + 2)) (j : Fin (n + 2 + 1)) {W : Quadratic} {a : Weight}
    (ha : W.Agrees a U) (hW : W.Preserves U (z.1 (j + 1)) (z.2 j + z.2 (j + 1)))
    (h₁ : 0 < z.2 j) (h₂ : 0 < z.2 (j + 1))
    (ht : z.2 j * (W.value (z.1 (j + 1 + 1)) - W.value (z.1 (j + 1))) -
      z.2 (j + 1) * (W.value (z.1 (j + 1)) - W.value (z.1 j)) -
      W.square * (z.2 j * z.2 (j + 1) * (z.2 j + z.2 (j + 1))) ≠ 0) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord (n + 2) → ℝ) (β : Buffers o), SmallBuffers β z δ →
      ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ComplementBound B o β (j + 1 + 1) N p C := by
  obtain ⟨δ, hδ, H⟩ := exists_pair_bound B hU z j ha hW h₁ h₂ ht N
  refine ⟨δ, hδ, fun o β hβ => ?_⟩
  obtain ⟨p, C, hC, h⟩ := H o β hβ
  let b := wordBound 0 jointTest_zero o β
  have hb0 : 0 ≤ b := wordBound_nonneg 0 jointTest_zero o β
  refine ⟨p, C * b ^ n, by positivity, fun k hk q => ?_⟩
  have e := complement_pair
    (fun i => diagMultiplier B.basis (gapSymbol B 0 jointTest_zero o β q k i))
    (fun i => markOp (U := U) 0 jointTest_zero o β q i) j
  have h1 := norm_path_le hb0
    (S := rotated (stepOp B 0 jointTest_zero o β q k) (j + 1 + 1)) (fun l =>
      norm_stepOp_le B 0 jointTest_zero o β q k _) n
  have h2 := h k hk q
  have hk0 : 0 ≤ k ^ N := pow_nonneg (zero_le_one.trans hk) N
  change ‖complement (fun i =>
    (diagMultiplier B.basis (gapSymbol B 0 jointTest_zero o β q k i)).comp
      (markOp (U := U) 0 jointTest_zero o β q i)) (markOp 0 jointTest_zero o β q (j + 1 + 1))
        (j + 1 + 1)‖ * k ^ N ≤ _
  rw [e]
  refine (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _))) hk0).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hb0 n)).trans (le_of_eq ?_)
  ring

/-- At every contact tuple with a strict turn the complementary estimate holds for small
buffers. -/
theorem contactCellBound_strictTurn : ContactCellBound StrictTurn := by
  intro v _
  refine ⟨1, one_pos, fun B n N z hz _ hR => ?_⟩
  obtain ⟨hn, j, c, hcone, hturn⟩ := hR
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hU : Bornology.IsBounded (tetrahedronInterior v : Set Point) :=
    ((finite_range v).isCompact_convexHull ℝ).isBounded.subset interior_subset
  have h₁ := (hz j).1
  have h₂ := (hz (j + 1)).1
  have hne : z.2 j * z.2 (j + 1) ≠ 0 := (mul_pos h₁ h₂).ne'
  have fin {W : Quadratic} (hW : W.Preserves (tetrahedronInterior v) (z.1 (j + 1))
      (z.2 j + z.2 (j + 1)))
      (ht : z.2 j * (W.value (z.1 (j + 1 + 1)) - W.value (z.1 (j + 1))) -
        z.2 (j + 1) * (W.value (z.1 (j + 1)) - W.value (z.1 j)) -
        W.square * (z.2 j * z.2 (j + 1) * (z.2 j + z.2 (j + 1))) ≠ 0) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ (o : BoxCoord (n + 2) → ℝ) (β : Buffers o), SmallBuffers β z δ →
        ∃ (t : Fin (n + 2 + 1)) (p : ℕ) (C : ℝ), 0 ≤ C ∧
          ComplementBound B o β t (N + 3) p C := by
    obtain ⟨a, ha⟩ := exists_agrees W hU
    obtain ⟨δ, hδ, H⟩ := exists_complementBound_of_turn B hU z j ha hW h₁ h₂ ht (N + 3)
    exact ⟨δ, hδ, fun o β hβ => ⟨j + 1 + 1, H o β hβ⟩⟩
  rcases hturn with hr | ⟨e, he, hx⟩
  · refine fin (radial_preserves hcone) ?_
    rw [radial_turn_value _ _ _ _ h₁ h₂]
    exact mul_ne_zero hne hr
  · refine fin (axial_preserves he hcone) ?_
    rw [axial_turn_value _ _ _ _ h₁ h₂]
    exact mul_ne_zero hne hx

end HearingTetrahedra.Wave.ForbiddenTrace.ContactDecay
