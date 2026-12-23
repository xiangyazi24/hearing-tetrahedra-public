import HearingTetrahedra.HeatPairs.SingleInsertionTerm

/-!
# The inverse for the type `single false` and its comparison with `triangle false`

The two half summands of the germ of a tetrahedron of type `single false` have the same residue, a multiple of the squared area product,
at their positive real poles.  A common germ of the types `triangle false` and `single false` therefore gives one area product.  For
two C germs the residue gives the product and the inner product of the short vectors, and the
two poles give the two short lengths.
-/

noncomputable section

namespace HearingTetrahedra.HeatPairs

open TetraGram CumulativeOrders ContactTypes WithLp
open scoped RealInnerProductSpace BigOperators Topology

/-- Two equal pairs of point masses at positive points have the same masses and positions. -/
theorem two_masses_match {p q p' q' r r' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ m, 0 < m → (if p = m then r else 0) + (if q = m then r else 0) =
      (if p' = m then r' else 0) + (if q' = m then r' else 0)) :
    r = r' ∧ ((p = p' ∧ q = q') ∨ (q = p' ∧ p = q')) := by
  have h₁ := h p hp
  have h₂ := h q hq
  have h₃ := h p' hp'
  have h₄ := h q' hq'
  have a₁ : p = p' ∨ p = q' := by
    by_contra! hn
    rw [if_pos rfl, if_neg hn.1.symm, if_neg hn.2.symm] at h₁
    split_ifs at h₁ <;> linarith
  have a₂ : q = p' ∨ q = q' := by
    by_contra! hn
    rw [if_pos rfl, if_neg hn.1.symm, if_neg hn.2.symm] at h₂
    split_ifs at h₂ <;> linarith
  have a₃ : p' = p ∨ p' = q := by
    by_contra! hn
    rw [if_pos rfl, if_neg hn.1.symm, if_neg hn.2.symm] at h₃
    split_ifs at h₃ <;> linarith
  have a₄ : q' = p ∨ q' = q := by
    by_contra! hn
    rw [if_pos rfl, if_neg hn.1.symm, if_neg hn.2.symm] at h₄
    split_ifs at h₄ <;> linarith
  have hpos : (p = p' ∧ q = q') ∨ (q = p' ∧ p = q') := by
    rcases a₁ with e | e
    · rcases a₂ with e' | e'
      · rcases a₄ with e'' | e''
        · exact Or.inr ⟨e', e''.symm⟩
        · exact Or.inl ⟨e, e''.symm⟩
      · exact Or.inl ⟨e, e'⟩
    · rcases a₂ with e' | e'
      · exact Or.inr ⟨e', e⟩
      · rcases a₃ with e'' | e''
        · exact Or.inl ⟨e''.symm, e'⟩
        · exact Or.inr ⟨e''.symm, e⟩
  refine ⟨?_, hpos⟩
  rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at h₁ <;>
    first | contradiction | linarith

/-- The two balance relations of a C labelling. -/
theorem AcuteSingletonLabelling.balance {v : Face → Point} {σ : Equiv.Perm Face}
    (h : AcuteSingletonLabelling v σ) :
    ⟪steps v (σ 1), steps v (σ 2)⟫ + ⟪steps v (σ 1), steps v (σ 3)⟫ = 0 ∧
      ⟪steps v (σ 2), steps v (σ 1)⟫ + ⟪steps v (σ 2), steps v (σ 3)⟫ = 0 := by
  have hb := relabel_balance v σ
  have e₁ := congrArg (fun p : Point => ⟪steps v (σ 1), p⟫) hb
  have e₂ := congrArg (fun p : Point => ⟪steps v (σ 2), p⟫) hb
  simp only [inner_add_right, inner_zero_right, real_inner_self_eq_norm_sq] at e₁ e₂
  have h₁ := h.1
  have h₂ := h.2.1
  rw [real_inner_comm] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- The two neighbours on the sphere may be exchanged in a C labelling. -/
theorem AcuteSingletonLabelling.swap {v : Face → Point} {σ : Equiv.Perm Face}
    (h : AcuteSingletonLabelling v σ) :
    AcuteSingletonLabelling v ((Equiv.swap 1 2).trans σ) := ⟨h.2.1, h.1, h.2.2⟩

/-- The scalar data of a C labelling: the long length is the diameter, and the
volume minor, the closure identity, and the pole data depend on the three short
lengths and one inner product. -/
structure AcuteScalars (v : Face → Point) (σ : Equiv.Perm Face) : Prop where
  /-- The inner product of the two short vectors not on the same chord. -/
  inner_pos : 0 < mergedInner v σ
  /-- The other summand has the same merged inner product. -/
  inner_swap : mergedInner v ((Equiv.swap 1 2).trans σ) = mergedInner v σ
  /-- The long area vector is a diameter. -/
  long_eq : faceArea v (σ 0) = 2 * rawMaximum v
  /-- Closure of the four area vectors. -/
  closure : faceArea v (σ 0) ^ 2 = faceArea v (σ 1) ^ 2 + faceArea v (σ 2) ^ 2 +
    faceArea v (σ 3) ^ 2 + 2 * mergedInner v σ
  /-- The volume minor. -/
  volume_eq : volumeMinor v = faceArea v (σ 1) ^ 2 * faceArea v (σ 2) ^ 2 *
    faceArea v (σ 3) ^ 2 - faceArea v (σ 0) ^ 2 * mergedInner v σ ^ 2
  /-- The retained minor of the first summand. -/
  minor_eq : retainedMinor v σ =
    faceArea v (σ 1) ^ 2 * (faceArea v (σ 0) ^ 2 - faceArea v (σ 1) ^ 2)
  /-- The retained minor of the second summand. -/
  minor_swap : retainedMinor v ((Equiv.swap 1 2).trans σ) =
    faceArea v (σ 2) ^ 2 * (faceArea v (σ 0) ^ 2 - faceArea v (σ 2) ^ 2)

/-- Every C labelling has these scalar data. -/
theorem AcuteSingletonLabelling.scalars {v : Face → Point} (hv : AffineIndependent ℝ v)
    {σ : Equiv.Perm Face} (h : AcuteSingletonLabelling v σ) : AcuteScalars v σ := by
  have hg := (insertionGeometry_of_acuteSingleton hv h).1
  have hb := h.balance
  have hn (i : Face) : ‖steps v i‖ = faceArea v i := StrictTie.Outward.outward_norm v i
  obtain ⟨hcd, -, -, -, -, ha⟩ := AreaNormals.TwoContactGram.key_relations (relabel_balance v σ) hb.1 hb.2
  have hr : rawMaximum v = ‖steps v (σ 0)‖ / 2 := by
    refine cumulativeRadius_of_singleton hv σ fun i => ?_
    fin_cases i
    · exact h.1.le
    · exact h.2.1.le
    · exact h.2.2.le
  have hj : retainedInner v σ = -faceArea v (σ 1) ^ 2 := by
    have := h.1
    rw [hn] at this
    rw [retainedInner]
    linarith
  have hj' : ⟪steps v (σ 0), steps v (σ 2)⟫ = -faceArea v (σ 2) ^ 2 := by
    have := h.2.1
    rw [hn] at this
    linarith
  have hG : retainedMinor v σ =
      faceArea v (σ 1) ^ 2 * (faceArea v (σ 0) ^ 2 - faceArea v (σ 1) ^ 2) := by
    rw [retainedMinor, hj]
    ring
  have hz : axisSq v σ = faceArea v (σ 0) ^ 2 - faceArea v (σ 1) ^ 2 := by
    rw [axisSq, hj]
    ring
  have hzp := axisSq_pos hv σ
  have hB := faceArea_pos v hv (σ 1)
  refine ⟨hg.merged_pos, hcd.symm, ?_, ?_, ?_, hG, ?_⟩
  · rw [hr, hn]
    ring
  · rw [hn, hn, hn, hn, ← hcd] at ha
    exact ha
  · have hc := hg.contact_sq
    rw [hj, hG, mergedMinor, hz] at hc
    rw [hz] at hzp
    have hne : faceArea v (σ 1) ^ 4 * (faceArea v (σ 0) ^ 2 - faceArea v (σ 1) ^ 2) ≠ 0 :=
      mul_ne_zero (by positivity) hzp.ne'
    apply mul_left_cancel₀ hne
    linear_combination hc
  · change faceArea v (σ 0) ^ 2 * faceArea v (σ 2) ^ 2 -
      ⟪steps v (σ 0), steps v (σ 2)⟫ ^ 2 = _
    rw [hj']
    ring

/-- The two short lengths are determined by their two pole values and the product. -/
theorem short_lengths_eq {a k x y d x' y' d' : ℝ} (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hx' : 0 < x') (hy' : 0 < y') (hd' : 0 < d')
    (hc : a = x + y + d + 2 * k) (hc' : a = x' + y' + d' + 2 * k)
    (hprod : x * y * d = x' * y' * d') (h₁ : x * (a - x) = x' * (a - x'))
    (h₂ : y * (a - y) = y' * (a - y')) : x = x' ∧ y = y' ∧ d = d' := by
  have e₁ : (x - x') * (a - x - x') = 0 := by linear_combination h₁
  have e₂ : (y - y') * (a - y - y') = 0 := by linear_combination h₂
  have hdv : d = a - x - y - 2 * k := by linarith
  have hdv' : d' = a - x' - y' - 2 * k := by linarith
  rcases mul_eq_zero.mp e₁ with f₁ | f₁ <;> rcases mul_eq_zero.mp e₂ with f₂ | f₂
  · exact ⟨by linarith, by linarith, by linarith⟩
  · have hxx : x = x' := by linarith
    have hyy : y' = a - y := by linarith
    subst hxx
    have hz : x * ((x + 2 * k) * (a - 2 * y)) = 0 := by
      rw [hdv, hdv', hyy] at hprod
      linear_combination hprod
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx.ne')).resolve_left
      (by positivity)
    exact ⟨rfl, by linarith, by linarith⟩
  · have hyy : y = y' := by linarith
    have hxx : x' = a - x := by linarith
    subst hyy
    have hz : y * ((y + 2 * k) * (a - 2 * x)) = 0 := by
      rw [hdv, hdv', hxx] at hprod
      linear_combination hprod
    have := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy.ne')).resolve_left
      (by positivity)
    exact ⟨by linarith, rfl, by linarith⟩
  · exact absurd rfl (by linarith : ¬ (a = a))

/-- A Gram match in two labellings gives a match after a face permutation. -/
theorem gram_match_of_labellings {v w : Face → Point} (σ τ : Equiv.Perm Face)
    (h : ∀ i j, ⟪steps v (σ i), steps v (σ j)⟫ = ⟪steps w (τ i), steps w (τ j)⟫) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  refine ⟨σ.symm.trans τ, fun i j => ?_⟩
  have e := h (σ.symm i) (σ.symm j)
  simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using e

/-- Two C labellings with the same poles, area product, volume, and radius have the same Gram. -/
theorem acuteSingleton_gram_of_poles {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face} (hσ : AcuteSingletonLabelling v σ)
    (hτ : AcuteSingletonLabelling w τ) (hV : volume v = volume w)
    (hR : rawMaximum v = rawMaximum w) (hP : faceAreaProduct v = faceAreaProduct w)
    (h₁ : (insertionTerm v (1 / 2) σ).pole = (insertionTerm w (1 / 2) τ).pole)
    (h₂ : (insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)).pole =
      (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).pole) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  have S := hσ.scalars hv
  have T := hτ.scalars hw
  obtain ⟨gv, gv'⟩ := insertionGeometry_of_acuteSingleton hv hσ
  obtain ⟨gw, gw'⟩ := insertionGeometry_of_acuteSingleton hw hτ
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have pv := (gv.values hv half).pole_sq
  have pv' := (gv'.values hv half).pole_sq
  have pw := (gw.values hw half).pole_sq
  have pw' := (gw'.values hw half).pole_sq
  have hD : volumeMinor v = volumeMinor w := by rw [volumeMinor, volumeMinor, hV]
  have ha : faceArea v (σ 0) = faceArea w (τ 0) := by rw [S.long_eq, T.long_eq, hR]
  have hpos (i : Face) := faceArea_pos v hv (σ i)
  have hpos' (i : Face) := faceArea_pos w hw (τ i)
  have hprod : faceArea v (σ 1) * faceArea v (σ 2) * faceArea v (σ 3) =
      faceArea w (τ 1) * faceArea w (τ 2) * faceArea w (τ 3) := by
    rw [← relabelled_area_product v σ, ← relabelled_area_product w τ, ha] at hP
    apply mul_left_cancel₀ (hpos' 0).ne'
    linear_combination hP
  have hprod' : faceArea v (σ 1) ^ 2 * faceArea v (σ 2) ^ 2 * faceArea v (σ 3) ^ 2 =
      faceArea w (τ 1) ^ 2 * faceArea w (τ 2) ^ 2 * faceArea w (τ 3) ^ 2 := by
    have := congrArg (fun x => x ^ 2) hprod
    simp only [mul_pow] at this
    exact this
  have hk : mergedInner v σ = mergedInner w τ := by
    have hv' := S.volume_eq
    have hw' := T.volume_eq
    rw [hD, hw', hprod', ha] at hv'
    have hne : faceArea w (τ 0) ^ 2 ≠ 0 := (pow_pos (hpos' 0) 2).ne'
    have hsq : mergedInner v σ ^ 2 = mergedInner w τ ^ 2 := by
      apply mul_left_cancel₀ hne
      linear_combination hv'
    exact (pow_left_inj₀ S.inner_pos.le T.inner_pos.le two_ne_zero).mp hsq
  have hkne : mergedInner w τ ^ 2 ≠ 0 := (pow_pos T.inner_pos 2).ne'
  rw [h₁, hR, hD, pw, S.minor_eq, T.minor_eq, hk, ha] at pv
  rw [h₂, hR, hD, pw', S.minor_swap, T.minor_swap, S.inner_swap, T.inner_swap, hk, ha] at pv'
  have q₁ := mul_left_cancel₀ hkne pv
  have q₂ := mul_left_cancel₀ hkne pv'
  have cv := S.closure
  rw [ha, hk] at cv
  obtain ⟨e₁, e₂, e₃⟩ := short_lengths_eq T.inner_pos (pow_pos (hpos 1) 2) (pow_pos (hpos 2) 2)
    (pow_pos (hpos 3) 2) (pow_pos (hpos' 1) 2) (pow_pos (hpos' 2) 2) (pow_pos (hpos' 3) 2)
    cv T.closure hprod' q₁.symm q₂.symm
  have root (i : Face) (e : faceArea v (σ i) ^ 2 = faceArea w (τ i) ^ 2) :
      ‖steps v (σ i)‖ = ‖steps w (τ i)‖ := by
    rw [steps, steps, StrictTie.Outward.outward_norm, StrictTie.Outward.outward_norm]
    exact (pow_left_inj₀ (hpos i).le (hpos' i).le two_ne_zero).mp e
  have hbd : ⟪steps v (σ 1), steps v (σ 3)⟫ = ⟪steps w (τ 1), steps w (τ 3)⟫ :=
    S.inner_swap.trans (hk.trans T.inner_swap.symm)
  obtain ⟨g00, g11, g22, g33, g01, g02, g03, g12, g13, g23⟩ :=
    AreaNormals.TwoContactGram.gram_determination (relabel_balance v σ) hσ.balance.1 hσ.balance.2
      (relabel_balance w τ) hτ.balance.1 hτ.balance.2 (root 1 e₁) (root 2 e₂) (root 3 e₃) hbd
  have sym {x y : Point} {x' y' : Point} (e : ⟪x, y⟫ = ⟪x', y'⟫) : ⟪y, x⟫ = ⟪y', x'⟫ := by
    rw [real_inner_comm, e, real_inner_comm]
  refine gram_match_of_labellings σ τ fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact g00
  · exact g01
  · exact g02
  · exact g03
  · exact sym g01
  · exact g11
  · exact g12
  · exact g13
  · exact sym g02
  · exact sym g12
  · exact g22
  · exact g23
  · exact sym g03
  · exact sym g13
  · exact sym g23
  · exact g33

/-- The external constant depends only on the volume and the radius. -/
theorem germScale_congr {v w : Face → Point} (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) : germScale v = germScale w := by
  rw [germScale, germScale, hV, hR]

/-- Equal volumes and normalized radii give equal raw radii. -/
theorem rawMaximum_congr_of {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) :
    rawMaximum v = rawMaximum w := by
  rw [← three_volume_mul_cumulativeRadius hv, ← three_volume_mul_cumulativeRadius hw, hV, hR]

/-- Equal residues of equally weighted summands give equal area products. -/
theorem areaProduct_eq_of_residue {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {σ τ : Equiv.Perm Face} {a b : ℝ}
    (S : InsertionValues v a σ) (T : InsertionValues w b τ) (gv : InsertionGeometry v σ)
    (hb : 0 < b) (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w)
    (h : (insertionTerm v a σ).residue * b = a * (insertionTerm w b τ).residue) (ha : 0 < a) :
    faceAreaProduct v = faceAreaProduct w := by
  have hr := rawMaximum_congr_of hv hw hV hR
  have hK := germScale_congr hV hR
  have hD : volumeMinor v = volumeMinor w := by rw [volumeMinor, volumeMinor, hV]
  have e₁ := S.residue
  have e₂ := T.residue
  have hKp := gv.germScale_pos hv
  rw [← hr, ← hK, ← hD] at e₂
  have hne : a * b * germScale v ≠ 0 := by positivity
  have hsq : faceAreaProduct v ^ 2 = faceAreaProduct w ^ 2 := by
    apply mul_left_cancel₀ hne
    linear_combination -b * e₁ + a * e₂ + (4 * rawMaximum v ^ 2 * volumeMinor v) * h
  have pos {z : Face → Point} (hz : AffineIndependent ℝ z) : 0 ≤ faceAreaProduct z := by
    unfold faceAreaProduct
    exact Finset.prod_nonneg fun i _ => (faceArea_pos z hz i).le
  exact (pow_left_inj₀ (pos hv) (pos hw) two_ne_zero).mp hsq

/-- A common C germ and common volume and radius recover the outward area Gram. -/
theorem acuteSingleton_gram_of_germ {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {c : ℕ → ℝ} (hvc : AcuteSingletonGerm v c)
    (hwc : AcuteSingletonGerm w c) (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) :
    ∃ ρ : Equiv.Perm Face, ∀ i j,
      ⟪steps v i, steps v j⟫ = ⟪steps w (ρ i), steps w (ρ j)⟫ := by
  obtain ⟨σ, hσ, hgv⟩ := hvc
  obtain ⟨τ, hτ, hgw⟩ := hwc
  obtain ⟨gv, gv'⟩ := insertionGeometry_of_acuteSingleton hv hσ
  obtain ⟨gw, gw'⟩ := insertionGeometry_of_acuteSingleton hw hτ
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have vv := gv.values hv half
  have vv' := gv'.values hv half
  have vw := gw.values hw half
  have vw' := gw'.values hw half
  let s : Fin 2 → InsertionTerm :=
    ![insertionTerm v (1 / 2) σ, insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)]
  let t : Fin 2 → InsertionTerm :=
    ![insertionTerm w (1 / 2) τ, insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)]
  have hs (i) : (s i).Centered := by
    fin_cases i
    · exact vv.centered
    · exact vv'.centered
  have ht (i) : (t i).Centered := by
    fin_cases i
    · exact vw.centered
    · exact vw'.centered
  rw [← hR] at hgw
  have he := hgv.eventuallyEq (gv.radius_pos hv) hgw
    (fun x => by simp only [InsertionTerm.profile_neg])
    (fun x => by simp only [InsertionTerm.profile_neg])
  have hsum : (fun x => ∑ i, (s i).profile x) =ᶠ[𝓝[≠] 0] fun x => ∑ j, (t j).profile x := by
    simp only [Fin.sum_univ_two]
    exact he
  have heq (z : Face → Point) (hz : AffineIndependent ℝ z) (π₁ π₂ : Equiv.Perm Face)
      (g : InsertionGeometry z π₁) (a : InsertionValues z (1 / 2) π₁)
      (b : InsertionValues z (1 / 2) π₂) :
      (insertionTerm z (1 / 2) π₂).residue = (insertionTerm z (1 / 2) π₁).residue := by
    have hr := g.rawMaximum_pos hz
    have hD := volumeMinor_pos hz
    exact mul_right_cancel₀ (by positivity) (b.residue.trans a.residue.symm)
  have hmass := two_masses_match vv.centered.pole_pos vv'.centered.pole_pos
    vw.centered.pole_pos vw'.centered.pole_pos vv.centered.residue_pos vw.centered.residue_pos
    (fun m hm => by
      have h := profile_sum_residue hs ht hsum hm
      simp only [Fin.sum_univ_two] at h
      change (if (insertionTerm v (1 / 2) σ).pole = m then _ else 0) +
        (if (insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)).pole = m then
          (insertionTerm v (1 / 2) ((Equiv.swap 1 2).trans σ)).residue else 0) =
        (if (insertionTerm w (1 / 2) τ).pole = m then _ else 0) +
        (if (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).pole = m then
          (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).residue else 0) at h
      rw [heq v hv σ _ gv vv vv', heq w hw τ _ gw vw vw'] at h
      exact h)
  have hP : faceAreaProduct v = faceAreaProduct w :=
    areaProduct_eq_of_residue hv hw vv vw gv half hV hR (by rw [hmass.1]; ring) half
  have hr := rawMaximum_congr_of hv hw hV hR
  rcases hmass.2 with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact acuteSingleton_gram_of_poles hv hw hσ hτ hV hr hP e₁ e₂
  · refine acuteSingleton_gram_of_poles hv hw hσ hτ.swap hV hr hP e₂ ?_
    have hτ2 : (Equiv.swap (1 : Face) 2).trans ((Equiv.swap 1 2).trans τ) = τ := by
      ext i
      simp
    rw [hτ2]
    exact e₁

/-- A tetrahedron of type `triangle false` and one of type `single false` with the same germ, volume and radius have the same product of the face areas. -/
theorem areaProduct_eq_of_mixed_germ {v w : Face → Point} (hv : AffineIndependent ℝ v)
    (hw : AffineIndependent ℝ w) {c : ℕ → ℝ} (hvc : SingleInsertionGerm v c)
    (hwc : AcuteSingletonGerm w c) (hV : volume v = volume w)
    (hR : Rigidity.cumulativeRadius v = Rigidity.cumulativeRadius w) :
    faceAreaProduct v = faceAreaProduct w := by
  obtain ⟨σ, hσ, hgv⟩ := hvc
  obtain ⟨τ, hτ, hgw⟩ := hwc
  have gv := insertionGeometry_of_singleInsertion hv hσ
  obtain ⟨gw, gw'⟩ := insertionGeometry_of_acuteSingleton hw hτ
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have vv := gv.values hv one_pos
  have vw := gw.values hw half
  have vw' := gw'.values hw half
  let s : Fin 1 → InsertionTerm := ![insertionTerm v 1 σ]
  let t : Fin 2 → InsertionTerm :=
    ![insertionTerm w (1 / 2) τ, insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)]
  have hs (i) : (s i).Centered := by
    fin_cases i
    exact vv.centered
  have ht (i) : (t i).Centered := by
    fin_cases i
    · exact vw.centered
    · exact vw'.centered
  rw [← hR] at hgw
  have he := hgv.eventuallyEq (gv.radius_pos hv) hgw
    (fun x => by simp only [InsertionTerm.profile_neg])
    (fun x => by simp only [InsertionTerm.profile_neg])
  have hsum : (fun x => ∑ i, (s i).profile x) =ᶠ[𝓝[≠] 0] fun x => ∑ j, (t j).profile x := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    exact he
  have key (m : ℝ) (hm : 0 < m) :
      (if (insertionTerm v 1 σ).pole = m then (insertionTerm v 1 σ).residue else 0) =
        (if (insertionTerm w (1 / 2) τ).pole = m then
          (insertionTerm w (1 / 2) τ).residue else 0) +
        (if (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).pole = m then
          (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).residue else 0) := by
    have h := profile_sum_residue hs ht hsum hm
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at h
    exact h
  have r₁ := vw.centered.residue_pos
  have r₂ := vw'.centered.residue_pos
  have hsame : (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).residue =
      (insertionTerm w (1 / 2) τ).residue := by
    have hr := gw.rawMaximum_pos hw
    have hD := volumeMinor_pos hw
    exact mul_right_cancel₀ (by positivity) (vw'.residue.trans vw.residue.symm)
  have p₁ : (insertionTerm v 1 σ).pole = (insertionTerm w (1 / 2) τ).pole := by
    by_contra hne
    have h := key _ vw.centered.pole_pos
    rw [if_neg hne, if_pos rfl] at h
    split_ifs at h <;> linarith
  have p₂ : (insertionTerm v 1 σ).pole =
      (insertionTerm w (1 / 2) ((Equiv.swap 1 2).trans τ)).pole := by
    by_contra hne
    have h := key _ vw'.centered.pole_pos
    rw [if_neg hne, if_pos rfl] at h
    split_ifs at h <;> linarith
  have h := key _ vv.centered.pole_pos
  rw [if_pos rfl, if_pos p₁.symm, if_pos p₂.symm, hsame] at h
  exact areaProduct_eq_of_residue hv hw vv vw gv half hV hR (by rw [h]; ring) one_pos

end HearingTetrahedra.HeatPairs
