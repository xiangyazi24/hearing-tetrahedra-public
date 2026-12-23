import HearingTetrahedra.GermFormula.BlockFractionalRecord

/-!
# Integrable envelope on two shared planar Wiener paths

The two labels need not be independent. Split the log weight into a
convex combination, and dominate that combination by its larger entry.
Strict inward drift is used only for the unbounded time interval.
-/
noncomputable section

namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory ProbabilityTheory BridgeLaw
open scoped InnerProductSpace ENNReal BigOperators

private def compObs (v : BlockPlane) (r : ℚ) (w : BridgeSpace BlockPlane) : ℝ :=
  ⟪motion (r:ℝ) w,v⟫_ℝ - ‖v‖^2*(r:ℝ)

private theorem compObs_exp_le (v : BlockPlane) (c : ℝ) {r : ℚ}
    (hr : 0 ≤ r) (w : BridgeSpace BlockPlane) :
    positiveExp (c*compObs v r w) ≤ fractionalRecord v c w :=
  le_iSup_of_le (⟨r,hr⟩ : Ici (0:ℚ)) le_rfl

private theorem exp_add_le (d t X Y A B : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hs : d+t=1) (hX : X ≤ d*A) (hY : Y ≤ t*B) :
    positiveExp (X+Y) ≤ positiveExp A + positiveExp B := by
  rcases le_total A B with h | h
  · apply le_trans _ (le_add_self : positiveExp B ≤ positiveExp A + positiveExp B)
    apply positiveExp_mono
    calc X+Y ≤ d*A+t*B := add_le_add hX hY
         _ ≤ d*B+t*B := add_le_add_left (mul_le_mul_of_nonneg_left h hd) _
         _ = B := by rw [← add_mul,hs,one_mul]
  · apply le_trans _ (le_self_add : positiveExp A ≤ positiveExp A + positiveExp B)
    apply positiveExp_mono
    calc X+Y ≤ d*A+t*B := add_le_add hX hY
         _ ≤ d*A+t*A := add_le_add_right (mul_le_mul_of_nonneg_left h ht) _
         _ = A := by rw [← add_mul,hs,one_mul]

private theorem unit_log_bound (D : PlanarBlock) {d k : ℝ} (hd : 0 < d)
    (hk : d*(1/2)*k = D.lam) (s : Icc (0:ℚ) 1) (w : TwoPaths BlockPlane) :
    D.lam * ⟪D.a,value D.q (-D.h) s w⟫_ℝ ≤
    d * ((1/2)*compObs (k • D.a) s w.2 + (1/2)*‖k • D.a‖^2) := by
  have hs0 : 0 ≤ (s.val:ℝ) := by exact_mod_cast s.prop.1
  have hs1 : (s.val:ℝ) ≤ 1 := by exact_mod_cast s.prop.2
  have hin : 0 ≤ ⟪D.a,D.h⟫_ℝ := by
    rw [real_inner_comm]
    exact (mul_nonneg D.lam_pos.le (sq_nonneg _)).trans D.ha.le
  unfold value compObs
  rw [if_neg (not_lt.mpr s.prop.1),inner_add_right,real_inner_smul_right,
    inner_neg_right,real_inner_smul_right,real_inner_comm D.a (motion _ _)]
  have e1 : d*(1/2)*(k*⟪D.a,motion (s.val:ℝ) w.2⟫_ℝ) =
      D.lam*⟪D.a,motion (s.val:ℝ) w.2⟫_ℝ := by rw [← mul_assoc,hk]
  have e2 := mul_nonneg (mul_nonneg D.lam_pos.le hs0) hin
  have e3 := mul_nonneg (mul_nonneg hd.le (sq_nonneg ‖k • D.a‖)) (sub_nonneg.mpr hs1)
  nlinarith only [e1,e2,e3]

private theorem long_log_bound (b drift : BlockPlane) {t c k lam : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hk : 0 < k) (hm : t*c*k = lam)
    (hgap : k*‖b‖^2 ≤ ⟪b,drift⟫_ℝ)
    {r : ℚ} (hr : 0 ≤ r) (w : BridgeSpace BlockPlane) :
    lam*(⟪b,motion (r:ℝ) w⟫_ℝ - (r:ℝ)*⟪b,drift⟫_ℝ) ≤
      t*(c*compObs (k • b) r w) := by
  have hrr : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have hdom := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht.le hc.le) hk.le) hrr)
    (sub_nonneg.mpr hgap)
  unfold compObs
  rw [← hm,real_inner_smul_right,real_inner_comm (motion _ _) b,norm_smul,
    Real.norm_of_nonneg hk.le,mul_pow]
  nlinarith only [hdom]

private theorem fractional_fst (v : BlockPlane) {c : ℝ} (hv : v ≠ 0)
    (hc : 0 < c) (hc1 : c < 1) :
    (∫⁻ w : TwoPaths BlockPlane, fractionalRecord v c w.1 ∂twoPathLaw BlockPlane) =
      ENNReal.ofReal (1/(1-c)) := by
  unfold twoPathLaw
  rw [lintegral_prod (fun w : TwoPaths BlockPlane => fractionalRecord v c w.1)
    ((measurable_fractionalRecord v c).comp measurable_fst).aemeasurable]
  simpa [lintegral_const] using fractionalRecord_mean hv hc hc1

private theorem fractional_snd (v : BlockPlane) {c : ℝ} (hv : v ≠ 0)
    (hc : 0 < c) (hc1 : c < 1) :
    (∫⁻ w : TwoPaths BlockPlane, fractionalRecord v c w.2 ∂twoPathLaw BlockPlane) =
      ENNReal.ofReal (1/(1-c)) := by
  unfold twoPathLaw
  rw [lintegral_prod_symm (fun w : TwoPaths BlockPlane => fractionalRecord v c w.2)
    ((measurable_fractionalRecord v c).comp measurable_snd).aemeasurable]
  simpa [lintegral_const] using fractionalRecord_mean hv hc hc1

/-- The product of the full second record and a single unit first record
is integrable, on the very same pair of Wiener halves. This dominates all
translated finite windows before the record difference is taken. -/
theorem planar_record_envelope_finite (D : PlanarBlock) :
    (∫⁻ w, emax D.lam D.a D.q (-D.h) (Icc 0 1) w *
        emax D.lam D.b D.q (-D.h) univ w ∂twoPathLaw BlockPlane) < ⊤ := by
  classical
  have ha : D.a ≠ 0 := by
    intro h; have := D.area_pos; simp [h] at this
  have hb : D.b ≠ 0 := by
    intro h; have := D.area_pos; simp [h] at this
  have hp : 0 < ‖D.b‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  let k := min ⟪D.b,D.q⟫_ℝ ⟪D.b,D.h⟫_ℝ / ‖D.b‖^2
  have hk : D.lam < k := by
    apply (lt_div_iff₀ hp).2
    rw [lt_min_iff,real_inner_comm D.q D.b,real_inner_comm D.h D.b]
    exact ⟨D.qb,D.hb⟩
  have hk0 : 0 < k := D.lam_pos.trans hk
  have kth : k*‖D.b‖^2 = min ⟪D.b,D.q⟫_ℝ ⟪D.b,D.h⟫_ℝ :=
    div_mul_cancel₀ _ hp.ne'
  obtain ⟨t,ht0,ht1⟩ := exists_between ((div_lt_one hk0).mpr hk)
  have ht : 0 < t := (div_pos D.lam_pos hk0).trans ht0
  let c := D.lam/(t*k)
  have hc : 0 < c := div_pos D.lam_pos (mul_pos ht hk0)
  have hc1 : c < 1 := (div_lt_one (mul_pos ht hk0)).mpr ((div_lt_iff₀ hk0).mp ht0)
  have hmul : t*c*k = D.lam := by dsimp [c]; field_simp
  let d := 1-t
  have hd : 0 < d := sub_pos.mpr ht1
  let u := 2*D.lam/d
  have hu : 0 < u := div_pos (mul_pos two_pos D.lam_pos) hd
  have hum : d*(1/2)*u = D.lam := by dsimp [u]; field_simp
  let va := u • D.a
  let vb := k • D.b
  have hva : va ≠ 0 := smul_ne_zero hu.ne' ha
  have hvb : vb ≠ 0 := smul_ne_zero hk0.ne' hb
  let C := positiveExp ((1/2)*‖va‖^2)
  let g := fun w : TwoPaths BlockPlane =>
    C*fractionalRecord va (1/2) w.2 + fractionalRecord vb c w.1 + fractionalRecord vb c w.2
  have hsum (w : TwoPaths BlockPlane) (s : Icc (0:ℚ) 1) (z : (univ : Set ℚ)) :
      positiveExp (D.lam*⟪D.a,value D.q (-D.h) s w⟫_ℝ) *
      positiveExp (D.lam*⟪D.b,value D.q (-D.h) z w⟫_ℝ) ≤ g w := by
    let A := (1/2)*compObs va s w.2 + (1/2)*‖va‖^2
    have hA : positiveExp A ≤ C*fractionalRecord va (1/2) w.2 := by
      have h := compObs_exp_le va (1/2) s.prop.1 w.2
      dsimp [A,C,positiveExp] at h ⊢
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm (ENNReal.ofReal (Real.exp ((1/2)*‖va‖^2)))]
      exact mul_le_mul_left h _
    rw [show ∀ x y : ℝ, positiveExp x * positiveExp y = positiveExp (x+y) from
      fun x y => by unfold positiveExp; rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]]
    have hA' := unit_log_bound D hd hum s w
    by_cases hz : z.val < 0
    · let r : ℚ := -z.val
      have hr : 0 ≤ r := neg_nonneg.mpr hz.le
      let B := c*compObs vb r w.1
      have hB : D.lam*⟪D.b,value D.q (-D.h) z w⟫_ℝ ≤ t*B := by
        have h := long_log_bound D.b D.q ht hc hk0 hmul (kth.trans_le (min_le_left _ _)) hr w.1
        simpa [B,vb,r,value,hz,inner_add_right,real_inner_smul_right,sub_eq_add_neg] using h
      exact (exp_add_le d t _ _ A B hd.le ht.le (by dsimp [d]; ring) hA' hB).trans
        ((add_le_add hA (compObs_exp_le vb c hr w.1)).trans le_self_add)
    · have hr := le_of_not_gt hz
      let B := c*compObs vb z.val w.2
      have hB : D.lam*⟪D.b,value D.q (-D.h) z w⟫_ℝ ≤ t*B := by
        have h := long_log_bound D.b D.h ht hc hk0 hmul (kth.trans_le (min_le_right _ _)) hr w.2
        simpa [B,vb,value,hz,inner_add_right,real_inner_smul_right,sub_eq_add_neg] using h
      apply (exp_add_le d t _ _ A B hd.le ht.le (by dsimp [d]; ring) hA' hB).trans
      exact add_le_add (hA.trans le_self_add) (compObs_exp_le vb c hr w.2)
  have hmajor (w : TwoPaths BlockPlane) :
      emax D.lam D.a D.q (-D.h) (Icc 0 1) w * emax D.lam D.b D.q (-D.h) univ w ≤ g w := by
    unfold emax
    rw [ENNReal.iSup_mul]
    apply iSup_le; intro s
    rw [ENNReal.mul_iSup]
    exact iSup_le (hsum w s)
  apply (lintegral_mono hmajor).trans_lt
  unfold g
  rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop),fractional_fst vb hvb hc hc1,
    fractional_snd vb hvb hc hc1,fractional_snd va hva (by norm_num) (by norm_num)]
  dsimp [C,positiveExp]
  finiteness

/-- First finiteness assertion of the record limit. -/
theorem planar_amplitude_ne_top (D : PlanarBlock) : D.amplitude ≠ ⊤ := by
  classical
  have hpair : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [PlanarBlock.amplitude,hpair,pair_blockMoment (show (0:Fin 2) ≠ 1 by decide)]
  simp only [if_neg (show (1:Fin 2) ≠ 0 by decide)]
  apply ne_of_lt
  exact (lintegral_mono fun w => mul_le_mul_left (tsub_le_self) _).trans_lt
    (planar_record_envelope_finite D)

end HearingTetrahedra.GermFormula.BlockAmplitude
