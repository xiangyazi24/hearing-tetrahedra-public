import HearingTetrahedra.Wave.ForbiddenTrace.ConeCover
import HearingTetrahedra.Wave.ImageEvaluation.SectionCover
import HearingTetrahedra.Wave.OrbitCover.FaceContact
import HearingTetrahedra.Wave.RowEvaluation.AltitudeEndFeet

/-!
# The end member of an altitude band at a tied row

A retracing closed ray which carries the contact set of a tied row runs through the two feet of the
row, half a period apart. No coordinates of the band are used.
-/

noncomputable section

open Filter Set Function
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.FourFacePaths HearingTetrahedra.ActiveRow HearingTetrahedra.Rigidity
open HearingTetrahedra.Inverse HearingTetrahedra.FirstActive HearingTetrahedra.Dirichlet
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.Wave.ImageEvaluation
open scoped Topology RealInnerProductSpace

namespace HearingTetrahedra.Wave.RowEvaluation

variable {v : Fin 4 → Point} {hv : AffineIndependent ℝ v} {L : ℝ} {hL : 0 < L}

/-- A part of a leg of unit speed has unit speed. -/
private theorem dist_of_leg {z : Path} (hlip : LipschitzWith 1 z) {a b u w : ℝ}
    (h : dist (z a) (z b) = b - a) (hau : a ≤ u) (huw : u ≤ w) (hwb : w ≤ b) :
    dist (z u) (z w) = w - u := by
  have d1 (s t : ℝ) (hst : s ≤ t) : dist (z s) (z t) ≤ t - s := by
    have h1 := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, dist_comm s, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst)] at h1
  refine le_antisymm (d1 u w huw) ?_
  have h2 := dist_triangle4 (z a) (z u) (z w) (z b)
  have h3 := d1 a u hau
  have h4 := d1 w b hwb
  linarith

/-- **The feet of a tied row on the end member of a band.** A retracing closed ray that enters
the interior and carries the contact set of a row with unit resultant is at the mirror foot at
some time and at the active foot half a period later. -/
theorem exists_tied_foot_times (P : PhysicalRow v hv L hL) (hQ : P.row.key.Q = 1) {z : Path}
    (hz : z ∈ rays v L) (hret : ∀ t, z (-t) = z t) (hin : ∃ t, z t ∈ tetrahedronInterior v)
    (hcar : PeriodicTrace.Carries v L (range (timeShift z)) P.contact) :
    ∃ t, z t = mirrorFoot v P.ρ P.s ∧ z (t + L / 2) = activeFoot v P.ρ P.t := by
  have hlip : LipschitzWith 1 z := lipschitz_of_periodicRay hz
  have hper : Function.Periodic z L := PeriodicRay.periodic hz
  obtain ⟨q, hq, hfeas, hclock, y, ⟨c, hy⟩, s₀, s₁, s₂, h01, h12, h20, e0, e1, e2⟩ := hcar
  have hyz (t : ℝ) : y t = z (t + c) := by rw [← hy, timeShift_apply]
  set t₀ := s₀ + c with ht₀
  set t₁ := s₁ + c with ht₁
  set t₂ := s₂ + c with ht₂
  have f0 : z t₀ = q.1 := (hyz s₀).symm.trans e0
  have f1 : z t₁ = q.2.1 := (hyz s₁).symm.trans e1
  have f2 : z t₂ = q.2.2 := (hyz s₂).symm.trans e2
  have h01' : t₀ ≤ t₁ := by linarith
  have h12' : t₁ ≤ t₂ := by linarith
  have h20' : t₂ ≤ t₀ + L := by linarith
  have f3 : z (t₀ + L) = q.1 := (hper t₀).trans f0
  have d1 (s t : ℝ) (hst : s ≤ t) : dist (z s) (z t) ≤ t - s := by
    have h1 := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, dist_comm s, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst)] at h1
  have l1 := d1 t₀ t₁ h01'
  have l2 := d1 t₁ t₂ h12'
  have l3 := d1 t₂ (t₀ + L) h20'
  rw [f0, f1] at l1
  rw [f1, f2] at l2
  rw [f2, f3] at l3
  rw [trianglePerimeter] at hclock
  have g1 : dist (z t₀) (z t₁) = t₁ - t₀ := by rw [f0, f1]; linarith
  have g2 : dist (z t₁) (z t₂) = t₂ - t₁ := by rw [f1, f2]; linarith
  have g3 : dist (z t₂) (z (t₀ + L)) = t₀ + L - t₂ := by rw [f2, f3]; linarith
  -- a time about which the ray is even is the time of a corner
  have corner (T : ℝ) (hT : ∀ h, z (T + h) = z (T - h)) :
      ∃ n : ℤ, t₀ = T + n • L ∨ t₁ = T + n • L ∨ t₂ = T + n • L := by
    set s := toIcoMod hL t₀ T with hs
    have hsm : s ∈ Ico t₀ (t₀ + L) := toIcoMod_mem_Ico hL t₀ T
    have hsT : s = T - toIcoDiv hL t₀ T • L := by rw [hs, toIcoMod]
    by_contra hc
    have hne (u : ℝ) (hu : u = t₀ ∨ u = t₁ ∨ u = t₂ ∨ u = t₀ + L) : s ≠ u := by
      intro h
      refine hc ?_
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨-toIcoDiv hL t₀ T, Or.inl (h.symm.trans (by rw [hsT, neg_smul, sub_eq_add_neg]))⟩
      · exact ⟨-toIcoDiv hL t₀ T,
          Or.inr (Or.inl (h.symm.trans (by rw [hsT, neg_smul, sub_eq_add_neg])))⟩
      · exact ⟨-toIcoDiv hL t₀ T,
          Or.inr (Or.inr (h.symm.trans (by rw [hsT, neg_smul, sub_eq_add_neg])))⟩
      · refine absurd hsm.2 ?_
        rw [h]
        exact lt_irrefl _
    have leg (a b : ℝ) (hab : dist (z a) (z b) = b - a) (ha : a < s) (hb : s < b) : False := by
      set h := min (s - a) (b - s) with hh
      have h0 : 0 < h := lt_min (by linarith) (by linarith)
      have h1 := dist_of_leg hlip hab (u := s - h) (w := s + h)
        (by linarith [min_le_left (s - a) (b - s)]) (by linarith)
        (by linarith [min_le_right (s - a) (b - s)])
      have h2 : z (s + h) = z (s - h) := by
        have e : s + h = T + h - toIcoDiv hL t₀ T • L := by rw [hsT]; ring
        have e' : s - h = T - h - toIcoDiv hL t₀ T • L := by rw [hsT]; ring
        rw [e, e', hper.sub_zsmul_eq, hper.sub_zsmul_eq, hT]
      rw [h2, dist_self] at h1
      linarith
    have n0 := hne t₀ (Or.inl rfl)
    have n1 := hne t₁ (Or.inr (Or.inl rfl))
    have n2 := hne t₂ (Or.inr (Or.inr (Or.inl rfl)))
    have a0 : t₀ < s := lt_of_le_of_ne hsm.1 n0.symm
    rcases lt_or_gt_of_ne n1 with h | h
    · exact leg t₀ t₁ g1 a0 h
    rcases lt_or_gt_of_ne n2 with h' | h'
    · exact leg t₁ t₂ g2 h h'
    exact leg t₂ (t₀ + L) g3 h' hsm.2
  have even0 (h : ℝ) : z (0 + h) = z (0 - h) := by rw [zero_add, zero_sub, hret]
  have evenH (h : ℝ) : z (L / 2 + h) = z (L / 2 - h) := by
    rw [← hret (L / 2 - h), ← hper (-(L / 2 - h))]
    congr 1
    ring
  have val {T u : ℝ} {n : ℤ} (h : u = T + n • L) : z u = z T := by rw [h, hper.zsmul n T]
  -- two corners half a period apart bound a leg
  have half {a b : ℝ} {m n : ℤ} (ha : a = 0 + m • L) (hb : b = L / 2 + n • L)
      (h : |b - a| ≤ L) : |b - a| = L / 2 := by
    rw [zsmul_eq_mul] at ha hb
    have e : b - a = L * (1 / 2 + ((n - m : ℤ) : ℝ)) := by
      rw [ha, hb]
      push_cast
      ring
    rw [e, abs_mul, abs_of_pos hL] at h ⊢
    have h1 : |1 / 2 + ((n - m : ℤ) : ℝ)| ≤ 1 := by
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hL
    have h2 := abs_le.mp h1
    have h3 : (-2 : ℤ) < n - m := by exact_mod_cast (show (-2 : ℝ) < ((n - m : ℤ) : ℝ) by linarith)
    have h4 : n - m < (1 : ℤ) := by exact_mod_cast (show ((n - m : ℤ) : ℝ) < 1 by linarith)
    obtain h5 | h5 : n - m = -1 ∨ n - m = 0 := by omega
    all_goals
      rw [h5]
      norm_num
      ring
  obtain ⟨m, hm⟩ := corner 0 even0
  obtain ⟨n, hn⟩ := corner (L / 2) evenH
  have hhalf : dist (z 0) (z (L / 2)) = L / 2 := by
    have pair {a b : ℝ} {m n : ℤ} (hab : a ≤ b) (hbL : b ≤ a + L) (g : dist (z a) (z b) = b - a)
        (h : a = 0 + m • L ∧ b = L / 2 + n • L ∨ b = 0 + m • L ∧ a = L / 2 + n • L) :
        dist (z 0) (z (L / 2)) = L / 2 := by
      have hb1 : |b - a| ≤ L := by rw [abs_of_nonneg (by linarith)]; linarith
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have h1 := half ha hb hb1
        rw [abs_of_nonneg (by linarith)] at h1
        rw [← val ha, ← val hb, g, h1]
      · have h1 := half hb ha (by rwa [abs_sub_comm])
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        rw [dist_comm, ← val ha, ← val hb, g, h1]
    have same {u : ℝ} {m n : ℤ} (h1 : u = 0 + m • L) (h2 : u = L / 2 + n • L) : False := by
      have h3 := half h1 h2 (by rw [sub_self, abs_zero]; exact hL.le)
      rw [sub_self, abs_zero] at h3
      linarith
    have wrap {m : ℤ} {T : ℝ} (h : t₀ = T + m • L) : t₀ + L = T + (m + 1) • L := by
      rw [h, add_smul, one_smul, add_assoc]
    rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn
    · exact (same hm hn).elim
    · exact pair h01' (by linarith) g1 (Or.inl ⟨hm, hn⟩)
    · exact pair h20' (by linarith) g3 (Or.inr ⟨wrap hm, hn⟩)
    · exact pair h01' (by linarith) g1 (Or.inr ⟨hm, hn⟩)
    · exact (same hm hn).elim
    · exact pair h12' (by linarith) g2 (Or.inl ⟨hm, hn⟩)
    · exact pair h20' (by linarith) g3 (Or.inl ⟨hm, wrap hn⟩)
    · exact pair h12' (by linarith) g2 (Or.inr ⟨hm, hn⟩)
    · exact (same hm hn).elim
  set A := z 0 with hA
  set B := z (L / 2) with hB
  -- every point of the ray lies on the segment between the two turning points
  have hseg (u : ℝ) : z u ∈ segment ℝ A B := by
    have inner (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ L / 2) : z τ ∈ segment ℝ A B := by
      have g : dist (z 0) (z (L / 2)) = L / 2 - 0 := by rw [sub_zero]; exact hhalf
      have a1 := dist_of_leg hlip g le_rfl h0 h1
      have a2 := dist_of_leg hlip g h0 h1 le_rfl
      rw [sub_zero] at a1
      exact mem_segment_iff_wbtw.mpr
        (dist_add_dist_eq_iff.mp (by rw [← hA, ← hB] at *; rw [a1, a2, hhalf]; ring))
    set s := toIcoMod hL (-(L / 2)) u with hs
    have hsm : s ∈ Ico (-(L / 2)) (-(L / 2) + L) := toIcoMod_mem_Ico hL _ u
    have hzs : z s = z u := by rw [hs, toIcoMod]; exact hper.sub_zsmul_eq _
    have habs : z |s| = z s := by
      rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hret]
    rw [← hzs, ← habs]
    exact inner _ (abs_nonneg _) (abs_le.mpr ⟨hsm.1, by linarith [hsm.2]⟩)
  -- the two turning points are corners, so the contact set is the segment between them
  have hcorner (T : ℝ) (n : ℤ) (h : t₀ = T + n • L ∨ t₁ = T + n • L ∨ t₂ = T + n • L) :
      z T = q.1 ∨ z T = q.2.1 ∨ z T = q.2.2 := by
    rcases h with h | h | h
    · exact Or.inl ((val h).symm.trans f0)
    · exact Or.inr (Or.inl ((val h).symm.trans f1))
    · exact Or.inr (Or.inr ((val h).symm.trans f2))
  have hA' := hcorner 0 m hm
  have hB' := hcorner (L / 2) n hn
  have hinA : ∀ i, 0 ≤ bary v i A := by
    rcases hA' with h | h | h <;> rw [hA, h]
    exacts [hfeas.1, hfeas.2.1, hfeas.2.2.1]
  have hinB : ∀ i, 0 ≤ bary v i B := by
    rcases hB' with h | h | h <;> rw [hB, h]
    exacts [hfeas.1, hfeas.2.1, hfeas.2.2.1]
  have hhull : contactSet q ⊆ segment ℝ A B := by
    refine convexHull_min ?_ (convex_segment A B)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    exacts [f0 ▸ hseg t₀, f1 ▸ hseg t₁, f2 ▸ hseg t₂]
  -- the heights along the segment
  have hbary (i : Face) {x : Point} (hx : x ∈ segment ℝ A B) :
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ bary v i x = a * bary v i A + b * bary v i B := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have h1 := bary_sub (v := v) i (a • A + b • B) A
    have h2 := bary_sub (v := v) i B A
    have h3 : a • A + b • B - A = b • (B - A) := by
      rw [show a = 1 - b by linarith]
      module
    rw [h3, real_inner_smul_right, ← h2] at h1
    rw [show a = 1 - b by linarith] at h1 ⊢
    linear_combination h1
  have hcover (i : Face) : bary v i A = 0 ∨ bary v i B = 0 := by
    have key (x : Point) (hx : x ∈ segment ℝ A B) (h0 : bary v i x = 0) :
        bary v i A = 0 ∨ bary v i B = 0 := by
      obtain ⟨a, b, ha, hb, hab, h⟩ := hbary i hx
      rw [h0] at h
      by_contra hc
      rw [not_or] at hc
      have pA := lt_of_le_of_ne (hinA i) (Ne.symm hc.1)
      have pB := lt_of_le_of_ne (hinB i) (Ne.symm hc.2)
      have h1 : a * bary v i A = 0 := le_antisymm
        (by linarith [mul_nonneg hb pB.le]) (mul_nonneg ha pA.le)
      have h2 : b * bary v i B = 0 := by linarith
      have a0 := (mul_eq_zero.mp h1).resolve_right pA.ne'
      have b0 := (mul_eq_zero.mp h2).resolve_right pB.ne'
      linarith
    rcases hfeas.2.2.2.2 i with h | h | h
    · exact key _ (f0 ▸ hseg t₀) (mem_faces.mp h)
    · exact key _ (f1 ▸ hseg t₁) (mem_faces.mp h)
    · exact key _ (f2 ▸ hseg t₂) (mem_faces.mp h)
  -- the mirror foot
  obtain ⟨hray, -, hlength, -, hs, ht⟩ := tied_perpendicular P hQ
  have hinj (a b : Face) (hab : a ≠ b) : P.ρ a ≠ P.ρ b := P.ρ.injective.ne hab
  set M := mirrorFoot v P.ρ P.s with hM
  set C := activeFoot v P.ρ P.t with hC
  have hM0 (i : Fin 4) (hi : i = 0 ∨ i = 1) : bary v (P.ρ i) M = 0 := by
    have h2 : P.ρ i ≠ P.ρ 2 := hinj i 2 (by rcases hi with rfl | rfl <;> decide)
    have h3 : P.ρ i ≠ P.ρ 3 := hinj i 3 (by rcases hi with rfl | rfl <;> decide)
    rw [hM, mirrorFoot, bary_line hv, if_neg h2, if_neg h3]
    ring
  have hM2 : 0 < bary v (P.ρ 2) M := by
    rw [hM, mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 2 3 (by decide))]
    linarith [hs.2]
  have hM3 : 0 < bary v (P.ρ 3) M := by
    rw [hM, mirrorFoot, bary_line hv, if_pos rfl, if_neg (hinj 3 2 (by decide))]
    linarith [hs.1]
  have hC2 (i : Fin 4) (hi : i = 2 ∨ i = 3) : bary v (P.ρ i) C = 0 := by
    have h0 : P.ρ i ≠ P.ρ 0 := hinj i 0 (by rcases hi with rfl | rfl <;> decide)
    have h1 : P.ρ i ≠ P.ρ 1 := hinj i 1 (by rcases hi with rfl | rfl <;> decide)
    rw [hC, activeFoot, bary_line hv, if_neg h0, if_neg h1]
    ring
  have hMm : M ∈ segment ℝ A B := by
    refine hhull (hq ▸ ?_)
    change M ∈ convexHull ℝ {P.cycle.1, P.cycle.2.1, P.cycle.2.2}
    exact subset_convexHull ℝ _ (by rw [P.cycle_contact]; exact mem_insert _ _)
  -- the mirror foot is one of the turning points
  have hend : M = A ∨ M = B := by
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hMm
    rcases ha.eq_or_lt with h | ha'
    · refine Or.inr ?_
      rw [← hx, ← h, zero_smul, zero_add, show b = 1 by linarith, one_smul]
    rcases hb.eq_or_lt with h | hb'
    · refine Or.inl ?_
      rw [← hx, ← h, zero_smul, add_zero, show a = 1 by linarith, one_smul]
    exfalso
    have zero (i : Fin 4) (hi : i = 0 ∨ i = 1) :
        bary v (P.ρ i) A = 0 ∧ bary v (P.ρ i) B = 0 := by
      obtain ⟨a', b', -, -, hab', h⟩ := hbary (P.ρ i) (x := M) ⟨a, b, ha, hb, hab, hx⟩
      have h1 := bary_sub (v := v) (P.ρ i) M A
      have h2 := bary_sub (v := v) (P.ρ i) B A
      have h3 : M - A = b • (B - A) := by
        rw [← hx, show a = 1 - b by linarith]
        module
      rw [h3, real_inner_smul_right, ← h2, hM0 i hi] at h1
      have pA := hinA (P.ρ i)
      have pB := hinB (P.ρ i)
      have h4 : a * bary v (P.ρ i) A + b * bary v (P.ρ i) B = 0 := by
        rw [show a = 1 - b by linarith]
        linear_combination -h1
      have h5 : a * bary v (P.ρ i) A = 0 := le_antisymm
        (by linarith [mul_nonneg hb pB]) (mul_nonneg ha pA)
      have h6 : b * bary v (P.ρ i) B = 0 := by linarith
      exact ⟨(mul_eq_zero.mp h5).resolve_left ha'.ne', (mul_eq_zero.mp h6).resolve_left hb'.ne'⟩
    obtain ⟨u, hu⟩ := hin
    have pos := (ForbiddenTrace.mem_tetrahedronInterior_iff_bary hv _).mp hu (P.ρ 0)
    obtain ⟨a', b', -, -, -, h⟩ := hbary (P.ρ 0) (hseg u)
    rw [h, (zero 0 (Or.inl rfl)).1, (zero 0 (Or.inl rfl)).2] at pos
    simp at pos
  -- the other turning point is the active foot
  have other (Y : Point) (hY : ∀ i, bary v i M = 0 ∨ bary v i Y = 0) (hd : dist M Y = L / 2) :
      Y = C := by
    have Y2 := (hY (P.ρ 2)).resolve_left hM2.ne'
    have Y3 := (hY (P.ρ 3)).resolve_left hM3.ne'
    have horth (i : Fin 4) (hi : i = 2 ∨ i = 3) : ⟪grad v (P.ρ i), Y - C⟫ = 0 := by
      rw [← bary_sub, hC2 i hi]
      rcases hi with rfl | rfl <;> simp [Y2, Y3]
    have hbal : C - M = -((L / 2) ^ 2 • (grad v (P.ρ 2) + grad v (P.ρ 3))) := by
      have h1 := (tied_perpendicular P hQ).2.1
      rw [hray, eq_neg_of_add_eq_zero_left h1, smul_neg]
    have hperp : ⟪Y - C, C - M⟫ = 0 := by
      rw [hbal, inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_comm,
        horth 2 (Or.inl rfl), real_inner_comm, horth 3 (Or.inr rfl)]
      ring
    have h1 : ‖(Y - C) + (C - M)‖ = L / 2 := by
      rw [sub_add_sub_cancel, ← dist_eq_norm, dist_comm, hd]
    have h2 : ‖C - M‖ = L / 2 := by rw [← dist_eq_norm, dist_comm, hlength]
    have h3 := norm_add_sq_real (Y - C) (C - M)
    rw [h1, h2, hperp] at h3
    have h4 : ‖Y - C‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  rcases hend with h | h
  · refine ⟨0, h.symm, ?_⟩
    rw [zero_add, ← hB]
    refine other B (fun i => ?_) (by rw [h, hhalf])
    rw [h]
    exact hcover i
  · refine ⟨L / 2, h.symm, ?_⟩
    have e : z (L / 2 + L / 2) = A := by
      rw [add_halves, hA, ← zero_add L, hper]
    rw [e]
    refine other A (fun i => ?_) (by rw [h, dist_comm, hhalf])
    rw [h]
    exact (hcover i).symm

end HearingTetrahedra.Wave.RowEvaluation
