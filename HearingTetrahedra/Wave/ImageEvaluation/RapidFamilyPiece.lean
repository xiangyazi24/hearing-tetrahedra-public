import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyRemoval
import HearingTetrahedra.Wave.ImageEvaluation.RapidFamilyNear

/-!
# One piece of the weight of a family of cells

A weight whose places are those of finitely many cells, and whose delays are nearly constant, has
a rapidly decaying trace.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology RealInnerProductSpace
open HearingTetrahedra.TetraGram hiding volume
open HearingTetrahedra.Dirichlet HearingTetrahedra.Wave.PeriodicTrace
open HearingTetrahedra.Wave.RowEvaluation HearingTetrahedra.Wave.OrbitCover
open HearingTetrahedra.FourFacePaths HearingTetrahedra.Wave.LocalModel
open HearingTetrahedra.Wave.ForbiddenTrace

namespace HearingTetrahedra.Wave.ImageEvaluation

variable {v : Fin 4 → Point} {L : ℝ} {m : ℕ} {ι : Type*}

/-- **Rapid decay of one piece.** The places are those of the cells in `S`, a ray `y₀` passes all
these cells, the delays in the support are close to `s₀`, the weight does not depend on marks away
from the places and is even under the mirror of a face in the marks at places on this face. -/
theorem CellFamily.rapidDecay_piece (F : CellFamily v L ι) (hv : AffineIndependent ℝ v)
    (B : DirichletEigenbasis (tetrahedronInterior v)) (forbidden : ForbiddenTrace) {ε : ℝ}
    (hiso : IsolatedPeriod v L ε) {S : Finset ι} {β : ι} (hβ : β ∈ S)
    (hmax : ∀ γ ∈ S, (F.cell γ).margin ≤ (F.cell β).margin) {y₀ : Path} (hy₀ : y₀ ∈ rays v L)
    (hy₀S : ∀ γ ∈ S, ∀ i, dist (y₀ (F.time γ i)) (F.ray γ (F.time γ i)) ≤ 2 * F.radius γ)
    {s₀ : Fin (m + 1) → ℝ} (hpos : ∀ i, 0 < s₀ i) (hmesh : ∀ i, s₀ i ≤ F.width / 4)
    (htotal : |∑ i, s₀ i - L| ≤ F.width / 64)
    {w : MarkedPoint m → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hgap : ∀ z ∈ tsupport w, ∀ j, 0 < z.2 j)
    (hperiod : ∀ z ∈ tsupport w, |∑ j, z.2 j - L| < ε)
    (hbox : ∀ z ∈ tsupport w, ∀ j, |z.2 j - s₀ j| ≤ F.width / (64 * (m + 1)))
    (hcell : ∀ z ∈ tsupport w, ∀ γ ∈ S, ∀ i,
      nearMeanSq F.width (F.time γ i) (F.center γ i) z ≤ F.radius γ ^ 2)
    (hind : ∀ (j) (z : MarkedPoint m) (q : Point),
      (∀ γ ∈ S, ∀ i, nearWeight F.width (F.time γ i) z.2 j = 0) →
      z.1 j ∈ (tetrahedronInterior v : Set Point) → q ∈ (tetrahedronInterior v : Set Point) →
      w (update z.1 j q, z.2) = w z)
    (heven : ∀ (j) (k : Face) (z : MarkedPoint m),
      (∀ γ ∈ S, ∀ i, nearWeight F.width (F.time γ i) z.2 j ≠ 0 → bary v k (F.center γ i) = 0) →
      (∃ γ ∈ S, ∃ i, bary v k (F.center γ i) = 0 ∧ ‖z.1 j - F.center γ i‖ ≤ 8 * F.radius γ) →
      w (update z.1 j (faceReflect v k (z.1 j)), z.2) = w z) :
    RapidDecay (dirichletTrace B w) := by
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = F.width := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ F.width_pos
  have hρR (γ) : 16 * ρ ≤ F.radius γ := hρdef ▸ F.width_le γ
  have hρL : 16 * ρ ≤ L := hρdef ▸ F.width_period
  have hL : 0 < L := by linarith
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = ∑ i, s₀ i := ⟨_, rfl⟩
  rw [← hρdef, ← hT₀] at htotal
  have hT0 := abs_le.mp htotal
  have hT0pos : 0 < T₀ := by linarith
  -- the places lie in the first two periods
  have htime (γ i) : 0 ≤ F.time γ i ∧ F.time γ i ≤ 2 * L := by
    have h1 := (F.cell γ).mem_Icc i
    exact ⟨(F.cell γ).start_nonneg.trans h1.1, h1.2.trans (by
      linarith [(F.cell γ).start_le])⟩
  -- every time has a mark near it
  have hmark (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2 * L) : ∃ j, ∃ k < 8,
      |markTime s₀ j + (k : ℕ) * T₀ - a| ≤ ρ / 2 := by
    rw [hT₀]
    have h1 (i) : s₀ i ≤ ρ / 2 := by
      have h2 : s₀ i ≤ ρ / 4 := hρdef ▸ hmesh i
      linarith
    refine exists_mark_near (fun i => (hpos i).le) h1 (hT₀ ▸ hT0pos) ha ?_
    rw [← hT₀]
    linarith
  -- mark times stay close over the support
  have hr : (m + 1 : ℝ) * (ρ / (64 * (m + 1))) = ρ / 64 := by
    field_simp
  have hmove (s : Fin (m + 1) → ℝ) (hs : ∀ i, |s i - s₀ i| ≤ ρ / (64 * (m + 1))) (j : Fin (m + 1)) :
      |markTime s j - markTime s₀ j| ≤ ρ / 64 ∧ |∑ i, s i - T₀| ≤ ρ / 64 := by
    refine ⟨(abs_sum_sub_sum_le hs _).trans hr.le, ?_⟩
    rw [hT₀]
    exact (abs_sum_sub_sum_le hs _).trans hr.le
  have hclose (s : Fin (m + 1) → ℝ) (hs : ∀ i, |s i - s₀ i| ≤ ρ / (64 * (m + 1)))
      (j : Fin (m + 1)) (k : ℕ) (hk : k < 8) (a : ℝ) :
      |(markTime s j + k * ∑ i, s i - a) - (markTime s₀ j + k * T₀ - a)| ≤ ρ / 8 := by
    obtain ⟨h1, h2⟩ := hmove s hs j
    have h3 : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    have h4 : |(k : ℝ) * (∑ i, s i - T₀)| ≤ 7 * (ρ / 64) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    rw [show (markTime s j + k * ∑ i, s i - a) - (markTime s₀ j + k * T₀ - a) =
      (markTime s j - markTime s₀ j) + k * (∑ i, s i - T₀) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  let J : Finset (Fin (m + 1)) := Finset.univ.filter fun j => ∃ γ ∈ S, ∃ i, ∃ k < 8,
    |markTime s₀ j + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ
  have hJ (j) : j ∈ J ↔ ∃ γ ∈ S, ∃ i, ∃ k < 8,
      |markTime s₀ j + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ := by simp [J]
  -- the weight near the places does not change the trace
  let E : MarkedPoint m → ℝ := F.near S s₀
  have hE : ContDiff ℝ ∞ E := F.contDiff_near S s₀
  have hwE : ContDiff ℝ ∞ fun z => w z * E z := hw.mul hE
  have hwEc : HasCompactSupport fun z => w z * E z := hwc.mul_right
  have hsubw : tsupport (fun z => w z * E z) ⊆ tsupport w := tsupport_mul_subset_left
  have hsame : RapidDecay fun k => dirichletTrace B w k -
      dirichletTrace B (fun z => w z * E z) k :=
    F.rapidDecay_sub_near hv B forbidden hiso S hpos hmesh (hρdef ▸ hT₀ ▸ htotal) hw hwc hgap
      hperiod hbox hcell
  suffices RapidDecay (dirichletTrace B fun z => w z * E z) from
    rapidDecay_of_eq (hsame.add this) fun k => by ring
  -- rotate a mark near the first place of the cell `β` to the front
  have hβ0 := htime β 0
  obtain ⟨j₀, k₀, hk₀, hj₀⟩ := hmark _ hβ0.1 hβ0.2
  have hj₀J : j₀ ∈ J := (hJ j₀).mpr ⟨β, hβ, 0, k₀, hk₀, hj₀.trans_lt (by linarith)⟩
  let u : MarkedPoint m → ℝ := fun z => w (rotate (-j₀) z) * E (rotate (-j₀) z)
  have hrot (z : MarkedPoint m) : u (rotate j₀ z) = w z * E z := by
    have h1 : rotate (-j₀) (rotate j₀ z) = z := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp [rotate]
    simp only [u, h1]
  have htr (k : ℝ) : dirichletTrace B (fun z => w z * E z) k = dirichletTrace B u k := by
    rw [← dirichletTrace_rotate B j₀ u k]
    simp only [hrot]
  have hrotc : Continuous (rotate (m := m) (-j₀)) := by
    refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun j => ?_)
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have hus : ContDiff ℝ ∞ u := by
    have h1 : ContDiff ℝ ∞ (rotate (m := m) (-j₀)) := by
      refine ContDiff.prodMk (contDiff_pi.mpr fun j => ?_) (contDiff_pi.mpr fun j => ?_)
      · exact (contDiff_apply ℝ Point _).comp contDiff_fst
      · exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
    exact hwE.comp h1
  have huc : HasCompactSupport u := by
    refine HasCompactSupport.intro (hwEc.isCompact.image (f := rotate j₀) ?_) fun z hz => ?_
    · refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun j => ?_)
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_snd
    by_contra h0
    refine hz ⟨rotate (-j₀) z, subset_tsupport (fun z => w z * E z) h0, ?_⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp [rotate]
  -- remove the marks away from the places
  let J' : Finset (Fin (m + 1)) := Finset.univ.filter fun j => j + j₀ ∈ J
  have hJ' (j) : j ∈ J' ↔ j + j₀ ∈ J := by simp [J']
  obtain ⟨p, hp⟩ : (tetrahedronInterior v : Set Point).Nonempty := by
    have h0 := (F.cell β).margin_pos
    rcases (F.cell β).good 0 with h1 | ⟨k, h1, h2⟩
    · exact ⟨_, h1 (Metric.mem_closedBall_self h0.le)⟩
    have hg := grad_ne_zero_of_independent hv k
    have hn := norm_pos_iff.mpr hg
    obtain ⟨t, ht⟩ : ∃ t, t = (F.cell β).margin / ‖grad v k‖ := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ div_pos h0 hn
    refine ⟨(F.ray β) ((F.cell β).τ (Fin.castSucc 0)) + t • grad v k,
      (mem_tetrahedronInterior_iff_bary hv _).mpr fun i => ?_⟩
    by_cases hi : i = k
    · rw [hi, bary_add, h1, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_pos ht0 (pow_pos hn 2)
    refine h2 (Metric.mem_closedBall.mpr (le_of_eq ?_)) i hi
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hn.ne']
  have huind : ∀ j ∉ J', ∀ z : MarkedPoint m,
      (∀ l, z.1 l ∈ (tetrahedronInterior v : Set Point)) →
      ∀ q ∈ (tetrahedronInterior v : Set Point),
      ((u (update z.1 j q, z.2) : ℝ) : ℂ) = ((u z : ℝ) : ℂ) := by
    intro j hj z hz q hq
    refine congrArg _ ?_
    have h1 : rotate (-j₀) (update z.1 j q, z.2) =
        (update (rotate (-j₀) z).1 (j + j₀) q, (rotate (-j₀) z).2) := by
      refine Prod.ext (funext fun l => ?_) rfl
      change update z.1 j q (l + -j₀) = update (fun a => z.1 (a + -j₀)) (j + j₀) q l
      by_cases h : l = j + j₀
      · subst h
        rw [update_self, add_neg_cancel_right, update_self]
      · have h2 : l + -j₀ ≠ j := fun h3 => h (by rw [← h3, neg_add_cancel_right])
        rw [update_of_ne h2, update_of_ne h]
    obtain ⟨x, hx⟩ : ∃ x, x = rotate (-j₀) z := ⟨_, rfl⟩
    have hxU : x.1 (j + j₀) ∈ (tetrahedronInterior v : Set Point) := hx ▸ hz _
    have hjJ : j + j₀ ∉ J := fun h => hj ((hJ' j).mpr h)
    simp only [u, h1, ← hx]
    by_cases hb : ∀ i, |x.2 i - s₀ i| ≤ ρ / (64 * (m + 1))
    swap
    · have h2 (x' : Fin (m + 1) → Point) : w (x', x.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hb (hρdef ▸ hbox (x', x.2) h)
      rw [h2, show w x = w (x.1, x.2) from rfl, h2, zero_mul, zero_mul]
    have hzero (γ) (hγ : γ ∈ S) (i) : nearWeight ρ (F.time γ i) x.2 (j + j₀) = 0 := by
      refine nearWeight_eq_zero hρ fun k hk => ?_
      by_contra hlt
      refine hjJ ((hJ _).mpr ⟨γ, hγ, i, k, hk, ?_⟩)
      have h2 := abs_le.mp (hclose x.2 hb (j + j₀) k hk (F.time γ i))
      have h3 := abs_lt.mp (not_le.mp hlt)
      rw [abs_lt]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    have h2 : w (update x.1 (j + j₀) q, x.2) = w x :=
      hind _ x q (hρdef ▸ hzero) hxU hq
    have h3 : E (update x.1 (j + j₀) q, x.2) = E x := by
      refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun γ hγ =>
        Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k hk => ?_
      split_ifs with hc
      swap
      · rfl
      have hl : l ≠ j + j₀ := by
        rintro rfl
        rw [← hρdef, ← hT₀] at hc
        exact hjJ ((hJ _).mpr ⟨γ, hγ, i, k, Finset.mem_range.mp hk, hc⟩)
      change plateau _ (‖update x.1 (j + j₀) q l - _‖ ^ 2) = _
      rw [update_of_ne hl]
    rw [h2, h3]
  have h0J' : (0 : Fin (m + 1)) ∈ J' := (hJ' 0).mpr (by rwa [zero_add])
  obtain ⟨n, e, w', he, he0, hrange, hw', htr', hsupp, hsym⟩ :=
    exists_reduced_marks (freq := eigenFrequency B) (orthonormal_eigenModes B)
      (carriedBy_eigenModes B) hp m _ (jointTest_ofReal hus huc) J' h0J' huind
  suffices RapidDecay (cyclicTrace (eigenModes B) (eigenFrequency B) w') from
    rapidDecay_of_eq this fun k => by
      rw [htr k]
      exact (htr' k).symm
  -- the times of the remaining marks
  let s₁ : Fin (m + 1) → ℝ := fun i => s₀ (i + j₀)
  have hs₁ (i) : 0 < s₁ i := hpos _
  have hs₁T : ∑ i, s₁ i = T₀ :=
    hT₀ ▸ Equiv.sum_comp (Equiv.addRight j₀) s₀
  let a₀ : ℝ := markTime s₀ j₀ + k₀ * T₀
  let t : Fin (n + 1) → ℝ := fun l => a₀ + markTime s₁ (e l)
  have htmono : StrictMono t := fun a b hab => by
    have := markTime_lt hs₁ (he hab)
    change a₀ + _ < a₀ + _
    linarith
  have hmarkzero (s : Fin (m + 1) → ℝ) : markTime s 0 = 0 :=
    Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
  have ht0 : t 0 = a₀ := by
    change a₀ + markTime s₁ (e 0) = a₀
    rw [he0, hmarkzero, add_zero]
  have hturn (l : Fin (n + 1)) : ∃ q : ℕ, q ≤ 1 ∧
      t l = markTime s₀ (e l + j₀) + ((k₀ + q : ℕ) : ℝ) * T₀ := by
    obtain ⟨q, hq⟩ := markTime_rotate s₀ j₀ (e l)
    rw [← hT₀] at hq
    have h1 := markTime_bounds hs₁ (e l)
    rw [hs₁T] at h1
    have h2 := markTime_bounds hpos j₀
    have h3 := markTime_bounds hpos (e l + j₀)
    rw [← hT₀] at h2 h3
    change markTime s₁ (e l) + _ = _ at hq
    have h4 : (-1 : ℝ) < q := by
      refine lt_of_mul_lt_mul_right ?_ hT0pos.le
      linarith [h1.1, h2.1, h3.2]
    have h5 : (q : ℝ) < 2 := by
      refine lt_of_mul_lt_mul_right ?_ hT0pos.le
      linarith [h1.2, h2.2, h3.1]
    have h6 : -1 < q := by exact_mod_cast h4
    have h7 : q < 2 := by exact_mod_cast h5
    obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
    refine ⟨q', by omega, ?_⟩
    change a₀ + markTime s₁ (e l) = _
    simp only [a₀, Nat.cast_add, Int.cast_natCast] at hq ⊢
    linear_combination hq
  have hbounds (l) : a₀ ≤ t l ∧ t l < a₀ + T₀ := by
    have h1 := markTime_bounds hs₁ (e l)
    rw [hs₁T] at h1
    exact ⟨le_add_of_nonneg_right h1.1, by change a₀ + _ < _; linarith [h1.2]⟩
  have ha₀ := abs_le.mp (show |a₀ - F.time β 0| ≤ ρ / 2 from hj₀)
  obtain ⟨C, hC⟩ : ∃ C, C = F.cell β := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = (F.cell β).margin := ⟨_, rfl⟩
  have hμ : 0 < μ := hμdef ▸ (F.cell β).margin_pos
  have hR₀ (γ) (hγ : γ ∈ S) : 128 * F.radius γ ≤ μ :=
    hμdef ▸ (F.radius_le γ).trans (hmax γ hγ)
  have hρμ : 2048 * ρ ≤ μ := by linarith [hR₀ β hβ, hρR β]
  -- there is a mark near every later place of the cell `β`
  have hnear (i : Fin ((F.cell β).size + 2)) (hi : i ≠ 0) :
      ∃ l, |t l - F.time β i| < 2 * ρ := by
    have h1 := htime β i
    obtain ⟨j, k, hk, h2⟩ := hmark _ h1.1 h1.2
    have hjJ : j ∈ J := (hJ j).mpr ⟨β, hβ, i, k, hk, h2.trans_lt (by linarith)⟩
    have h3 : j - j₀ ∈ J' := (hJ' _).mpr (by rwa [sub_add_cancel])
    obtain ⟨l, hl⟩ := (hrange _).mp h3
    obtain ⟨q, _, hq⟩ := hturn l
    rw [hl, sub_add_cancel] at hq
    have h4 := abs_le.mp h2
    have h5 := (F.cell β).sub_start hi
    rw [← hμdef] at h5
    change μ ≤ F.time β i - F.time β 0 ∧ F.time β i - F.time β 0 ≤ L - μ at h5
    have h6 := hbounds l
    let d : ℤ := (k₀ + q : ℕ) - (k : ℤ)
    have hd : t l - F.time β i = d * T₀ + (markTime s₀ j + k * T₀ - F.time β i) := by
      rw [hq]
      simp only [d]
      push_cast
      ring
    have hd1 : (-1 : ℝ) < d := by
      refine lt_of_mul_lt_mul_right ?_ hT0pos.le
      linarith [h4.2, h5.1, h6.1, ha₀.1]
    have hd2 : (d : ℝ) < 1 := by
      refine lt_of_mul_lt_mul_right ?_ hT0pos.le
      linarith [h4.1, h5.2, h6.2, ha₀.2]
    have hd0 : d = 0 := by
      have h7 : -1 < d := by exact_mod_cast hd1
      have h8 : d < 1 := by exact_mod_cast hd2
      omega
    refine ⟨l, ?_⟩
    rw [hd, hd0, Int.cast_zero, zero_mul, zero_add]
    exact h2.trans_lt (by linarith)
  -- the first mark past the first passage
  have h10 : (1 : Fin ((F.cell β).size + 2)) ≠ 0 := by simp
  have hτ1 : F.time β 1 = (F.cell β).τ 1 := rfl
  have hτ0 : F.time β 0 = (F.cell β).τ 0 := rfl
  have h01 : μ ≤ F.time β 1 - F.time β 0 := by
    have h1 := ((F.cell β).sub_start h10).1
    rw [hμdef]
    exact h1
  let P : Finset (Fin (n + 1)) := Finset.univ.filter fun l => F.time β 1 - 4 * ρ ≤ t l
  have hPmem (l) : l ∈ P ↔ F.time β 1 - 4 * ρ ≤ t l := by simp [P]
  obtain ⟨l₁, hl₁⟩ := hnear 1 h10
  have hP : P.Nonempty := ⟨l₁, (hPmem _).mpr (by linarith [(abs_lt.mp hl₁).1])⟩
  obtain ⟨p', hp'def⟩ : ∃ p', p' = P.min' hP := ⟨_, rfl⟩
  have hp'1 : F.time β 1 - 4 * ρ ≤ t p' := (hPmem _).mp (hp'def ▸ P.min'_mem hP)
  have hp'2 : t p' ≤ F.time β 1 + 2 * ρ := by
    have h1 : p' ≤ l₁ := hp'def ▸ P.min'_le l₁ ((hPmem _).mpr (by
      linarith [(abs_lt.mp hl₁).1]))
    have h2 := htmono.monotone h1
    linarith [(abs_lt.mp hl₁).2]
  have hbefore (l) (hl : l < p') : t l < F.time β 1 - 4 * ρ := by
    by_contra h
    exact absurd (hp'def ▸ P.min'_le l ((hPmem _).mpr (not_lt.mp h))) (not_le.mpr hl)
  have hp'0 : p' ≠ 0 := by
    intro h
    rw [h, ht0] at hp'1
    linarith [ha₀.2]
  have hn : 1 ≤ n := by
    have h1 : (p' : ℕ) ≠ 0 := fun h => hp'0 (Fin.ext h)
    have h2 := p'.isLt
    omega
  -- the passage of every gap
  let Q (l : Fin (n + 1)) : Finset (Fin ((F.cell β).size + 2)) :=
    Finset.univ.filter fun i => F.time β i - 4 * ρ ≤ t l
  have hQ (l) : (Q l).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    linarith [ha₀.1, (hbounds l).1]⟩⟩
  let c (l : Fin (n + 1)) : Fin ((F.cell β).size + 2) :=
    if l < p' then 0 else (Q l).max' (hQ l)
  let next (l : Fin (n + 1)) : ℝ := if h : (l : ℕ) + 1 < n + 1 then t ⟨l + 1, h⟩ else a₀ + T₀
  have hc (l) : F.time β (c l) - 4 * ρ ≤ t l ∧
      next l ≤ (F.cell β).τ (c l).succ + 4 * ρ := by
    by_cases hl : l < p'
    · have hcl : c l = 0 := if_pos hl
      have h1 : (l : ℕ) + 1 < n + 1 := by
        have := Fin.lt_def.mp hl
        have := p'.isLt
        omega
      refine ⟨by rw [hcl]; linarith [ha₀.1, (hbounds l).1], ?_⟩
      have h2 : (⟨l + 1, h1⟩ : Fin (n + 1)) ≤ p' := by
        have := Fin.lt_def.mp hl
        rw [Fin.le_def]
        change (l : ℕ) + 1 ≤ p'
        omega
      have h3 := htmono.monotone h2
      rw [show next l = t ⟨l + 1, h1⟩ from dif_pos h1, hcl, Fin.succ_zero_eq_one, ← hτ1]
      linarith
    have hcl : c l = (Q l).max' (hQ l) := if_neg hl
    have h1 := (Finset.mem_filter.mp ((Q l).max'_mem (hQ l))).2
    refine ⟨hcl ▸ h1, ?_⟩
    have hbound : next l ≤ a₀ + T₀ := by
      change (if h : (l : ℕ) + 1 < n + 1 then t ⟨l + 1, h⟩ else a₀ + T₀) ≤ _
      split_ifs with h
      · exact (hbounds _).2.le
      · exact le_rfl
    by_cases hi : ((c l : ℕ) + 1) < (F.cell β).size + 2
    swap
    · have h2 : (c l).succ = Fin.last ((F.cell β).size + 2) := by
        apply Fin.ext
        have := (c l).isLt
        rw [Fin.val_succ, Fin.val_last]
        omega
      rw [h2, (F.cell β).period, ← hτ0]
      linarith [ha₀.2]
    obtain ⟨i', hi'⟩ : ∃ i' : Fin ((F.cell β).size + 2), (i' : ℕ) = c l + 1 := ⟨⟨_, hi⟩, rfl⟩
    have h2 : (c l).succ = i'.castSucc := Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, hi'])
    have h3 : t l < F.time β i' - 4 * ρ := by
      by_contra h
      have h4 := (Q l).le_max' i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
      rw [← hcl, Fin.le_def, hi'] at h4
      omega
    have h4 : i' ≠ 0 := fun h => by
      rw [h, Fin.val_zero] at hi'
      omega
    obtain ⟨l', hl'⟩ := hnear i' h4
    have h5 := abs_lt.mp hl'
    have h6 : l < l' := htmono.lt_iff_lt.mp (by linarith [h5.1])
    have h7 : (l : ℕ) + 1 < n + 1 := by
      have := Fin.lt_def.mp h6
      have := l'.isLt
      omega
    have h8 : (⟨l + 1, h7⟩ : Fin (n + 1)) ≤ l' := by
      have := Fin.lt_def.mp h6
      rw [Fin.le_def]
      change (l : ℕ) + 1 ≤ l'
      omega
    have h9 := htmono.monotone h8
    rw [show next l = t ⟨l + 1, h7⟩ from dif_pos h7, h2,
      show (F.cell β).τ i'.castSucc = F.time β i' from rfl]
    linarith [h5.2]
  let d₀ (l : Fin (n + 1)) : ℝ := next l - t l
  have hd₀ (l) : 0 ≤ d₀ l := by
    refine sub_nonneg.mpr ?_
    change t l ≤ if h : (l : ℕ) + 1 < n + 1 then t ⟨l + 1, h⟩ else a₀ + T₀
    split_ifs with h
    · exact htmono.monotone (Fin.le_def.mpr (Nat.le_succ _))
    · exact (hbounds l).2.le
  -- the ray `y₀` stays close to the ray of the cell `β`
  have hlip₀ := lipschitz_of_periodicRay hy₀
  have hlip (a b : ℝ) : dist (y₀ a) (y₀ b) ≤ |a - b| := by
    have h1 := hlip₀.dist_le_mul a b
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  have hper₀ : Function.Periodic y₀ L := PeriodicRay.periodic hy₀
  have hβy (i) : dist (y₀ (F.time β i)) (F.ray β (F.time β i)) ≤ μ / 32 :=
    (hy₀S β hβ i).trans (by linarith [hR₀ β hβ])
  have hroom (l) : Metric.closedBall (y₀ (t l)) (d₀ l + μ / 8 + 2 * (μ / 8)) ⊆
      offFaces v ((F.cell β).faces (c l)) := by
    intro x hx
    refine (F.cell β).room (c l) (Metric.mem_closedBall.mpr ?_)
    rw [← hμdef]
    obtain ⟨h1, h2⟩ := hc l
    have h3 := Metric.mem_closedBall.mp hx
    have h4 := dist_triangle4 x (y₀ (t l)) (y₀ (F.time β (c l))) (F.ray β (F.time β (c l)))
    have h5 := hlip (t l) (F.time β (c l))
    have h6 := hβy (c l)
    have h7 : |t l - F.time β (c l)| + d₀ l ≤
        (F.cell β).τ (c l).succ - (F.cell β).τ (c l).castSucc + 12 * ρ := by
      change _ + (next l - t l) ≤ _ - F.time β (c l) + 12 * ρ
      have h8 : d₀ l = next l - t l := rfl
      have h9 := hd₀ l
      rcases le_total (F.time β (c l)) (t l) with h10 | h10
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith)]
        linarith
    change dist x (F.ray β (F.time β (c l))) ≤ _
    linarith
  -- the place that is near a mark of the reduced weight
  have hplace (l : Fin (n + 1)) : ∃ γ ∈ S, ∃ i, ∃ k < 8,
      |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ :=
    (hJ _).mp ((hJ' _).mp ((hrange _).mpr ⟨l, rfl⟩))
  have hnearc (l : Fin (n + 1)) (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2)) (k : ℕ)
      (hk : k < 8) (hik : |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ) :
      dist (F.center γ i) (y₀ (t l)) ≤ 2 * F.radius γ + 3 * ρ := by
    obtain ⟨q, hq1, hq⟩ := hturn l
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = markTime s₀ (e l + j₀) + k * T₀ - F.time γ i := ⟨_, rfl⟩
    let d : ℝ := ((k₀ + q : ℕ) : ℝ) - k
    have hd : |d| ≤ 8 := by
      have h4 : (k₀ : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hk₀
      have h5 : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have h6 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      have h7 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
      have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have h9 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      rw [abs_le]
      simp only [d, Nat.cast_add]
      constructor <;> linarith
    have ht : t l - ((k₀ + q : ℕ) - (k : ℤ) : ℤ) * L = F.time γ i + δ + d * (T₀ - L) := by
      rw [hq, hδ]
      simp only [d]
      push_cast
      ring
    have h4 : y₀ (t l) = y₀ (F.time γ i + δ + d * (T₀ - L)) := by
      rw [← ht]
      exact (hper₀.sub_int_mul_eq _).symm
    have h5 : dist (y₀ (F.time γ i)) (y₀ (t l)) ≤ 3 * ρ := by
      rw [h4]
      refine (hlip _ _).trans ?_
      rw [show F.time γ i - (F.time γ i + δ + d * (T₀ - L)) = -(δ + d * (T₀ - L)) by ring,
        abs_neg]
      refine (abs_add_le _ _).trans ?_
      have h6 : |d * (T₀ - L)| ≤ 8 * (ρ / 64) := by
        rw [abs_mul]
        exact mul_le_mul hd htotal (abs_nonneg _) (by norm_num)
      have h7 : |δ| < 2 * ρ := hδ ▸ hik
      linarith
    have h6 := hy₀S γ hγ i
    rw [dist_comm] at h6
    have h7 := dist_triangle (F.center γ i) (y₀ (F.time γ i)) (y₀ (t l))
    change dist (F.center γ i) (y₀ (F.time γ i)) ≤ _ at h6
    linarith
  -- the types of the places
  have hcen (γ : ι) (i : Fin ((F.cell γ).size + 2)) :
      Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆
        (tetrahedronInterior v : Set Point) ∨
      ∃ k : Face, bary v k (F.center γ i) = 0 ∧
        Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ offFaces v {k} :=
    (F.cell γ).good i
  let Inter (l : Fin (n + 1)) : Prop := ∃ γ ∈ S, ∃ i, ∃ k < 8,
    |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ ∧
      Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ (tetrahedronInterior v : Set Point)
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun l => ¬ Inter l
  have hA (l) : l ∈ A ↔ ¬ Inter l := by simp [A]
  have hfaceex (l) (hl : l ∈ A) : ∃ γ ∈ S, ∃ i, ∃ k < 8,
      |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ ∧
      ∃ κ : Face, bary v κ (F.center γ i) = 0 ∧
        Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ offFaces v {κ} := by
    obtain ⟨γ, hγ, i, k, hk, hik⟩ := hplace l
    refine ⟨γ, hγ, i, k, hk, hik, (hcen γ i).resolve_left fun h => ?_⟩
    exact (hA l).mp hl ⟨γ, hγ, i, k, hk, hik, h⟩
  let κ (l : Fin (n + 1)) : Face :=
    if h : ∃ κ : Face, ∃ γ ∈ S, ∃ i, ∃ k < 8,
      |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ ∧
      bary v κ (F.center γ i) = 0 ∧
      Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ offFaces v {κ}
    then h.choose else 0
  have hκ (l) (hl : l ∈ A) : ∃ γ ∈ S, ∃ i, ∃ k < 8,
      |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ ∧
      bary v (κ l) (F.center γ i) = 0 ∧
      Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ offFaces v {κ l} := by
    have h : ∃ κ : Face, ∃ γ ∈ S, ∃ i, ∃ k < 8,
        |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ ∧
        bary v κ (F.center γ i) = 0 ∧
        Metric.closedBall (F.center γ i) (F.cell γ).margin ⊆ offFaces v {κ} := by
      obtain ⟨γ, hγ, i, k, hk, hik, κ', h1, h2⟩ := hfaceex l hl
      exact ⟨κ', γ, hγ, i, k, hk, hik, h1, h2⟩
    simp only [κ, dif_pos h]
    exact h.choose_spec
  -- all places near a face mark are on the same face
  have hfaceC (l) (hl : l ∈ A) (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2)) (k : ℕ)
      (hk : k < 8) (hik : |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ) :
      bary v (κ l) (F.center γ i) = 0 := by
    obtain ⟨γ₁, hγ₁, i₁, k₁, hk₁, hik₁, h1, h2⟩ := hκ l hl
    have h3 := hnearc l γ hγ i k hk hik
    have h4 := hnearc l γ₁ hγ₁ i₁ k₁ hk₁ hik₁
    have h5 : dist (F.center γ i) (F.center γ₁ i₁) ≤
        2 * F.radius γ + 2 * F.radius γ₁ + 6 * ρ := by
      have h6 := dist_triangle (F.center γ i) (y₀ (t l)) (F.center γ₁ i₁)
      rw [dist_comm (y₀ (t l))] at h6
      linarith
    have hR₁ := F.radius_le γ
    have hR₂ := F.radius_le γ₁
    rcases hcen γ i with h6 | ⟨k', h6, h7⟩
    · exact absurd ⟨γ, hγ, i, k, hk, hik, h6⟩ ((hA l).mp hl)
    rcases le_total (F.cell γ).margin (F.cell γ₁).margin with hm | hm
    · have h8 : F.center γ i ∈ Metric.closedBall (F.center γ₁ i₁) (F.cell γ₁).margin := by
        rw [Metric.mem_closedBall]
        linarith [hρR γ, hρR γ₁]
      by_cases h9 : k' = κ l
      · rwa [h9] at h6
      have h10 := h2 h8 k' h9
      rw [h6] at h10
      exact absurd h10 (lt_irrefl 0)
    · have h8 : F.center γ₁ i₁ ∈ Metric.closedBall (F.center γ i) (F.cell γ).margin := by
        rw [Metric.mem_closedBall, dist_comm]
        linarith [hρR γ, hρR γ₁]
      by_cases h9 : κ l = k'
      · rwa [h9]
      have h10 := h7 h8 (κ l) h9
      rw [h1] at h10
      exact absurd h10 (lt_irrefl 0)
  -- the support of the reduced weight
  have hred (z' : MarkedPoint n) (hz' : z' ∈ tsupport w') :
      (∀ l : Fin (n + 1), dist (z'.1 l) (y₀ (t l)) ≤ μ / 8 ∧
        (l ∉ A → z'.1 l ∈ (tetrahedronInterior v : Set Point)) ∧
        (l ∈ A → z'.1 l ∈ offFaces v {κ l}) ∧ 0 < z'.2 l ∧
        |z'.2 l - d₀ l| ≤ ρ / 32 ∧ |markTime z'.2 l - markTime s₁ (e l)| ≤ ρ / 64) := by
    obtain ⟨zu, hzu, h1, h2, h3⟩ := hsupp z' hz'
    have hzu' : zu ∈ tsupport u :=
      (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero u) hzu
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = rotate (-j₀) zu := ⟨_, rfl⟩
    have hZs : Z ∈ tsupport fun z => w z * E z := by
      rw [hZ]
      exact tsupport_comp_subset_preimage (fun z => w z * E z) hrotc hzu'
    have hZw : Z ∈ tsupport w := hsubw hZs
    have hZx (j) : Z.1 (j + j₀) = zu.1 j := by
      rw [hZ]
      simp [rotate]
    have hzu2 : zu.2 = fun i => Z.2 (i + j₀) := by
      funext i
      rw [hZ]
      simp [rotate]
    have hzb : ∀ i, |Z.2 i - s₀ i| ≤ ρ / (64 * (m + 1)) := hρdef ▸ hbox Z hZw
    have hzb₁ (i) : |zu.2 i - s₁ i| ≤ ρ / (64 * (m + 1)) := by
      rw [hzu2]
      exact hzb _
    have hzupos (i) : 0 < zu.2 i := by
      rw [hzu2]
      exact hgap Z hZw _
    have htimes (j : Fin (m + 1)) : |markTime zu.2 j - markTime s₁ j| ≤ ρ / 64 :=
      (abs_sum_sub_sum_le hzb₁ _).trans hr.le
    have htot : |∑ i, zu.2 i - T₀| ≤ ρ / 64 := by
      rw [← hs₁T]
      exact (abs_sum_sub_sum_le hzb₁ _).trans hr.le
    intro l
    have hxγ (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2)) (k : ℕ) (hk : k < 8)
        (hik : |markTime s₀ (e l + j₀) + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ) :
        dist (z'.1 l) (F.center γ i) ≤ 8 * F.radius γ := by
      have hEclosed : ‖Z.1 (e l + j₀) - F.center γ i‖ ≤ 8 * F.radius γ := by
        have hclosed : IsClosed {z : MarkedPoint m |
            ‖z.1 (e l + j₀) - F.center γ i‖ ≤ 8 * F.radius γ} :=
          isClosed_le (((continuous_apply _).comp continuous_fst).sub continuous_const).norm
            continuous_const
        refine closure_minimal (fun z hz => ?_) hclosed hZs
        have h4 := (mul_ne_zero_iff.mp hz).2
        have h5 := Finset.prod_ne_zero_iff.mp h4 (e l + j₀) (Finset.mem_univ _)
        have h6 := Finset.prod_ne_zero_iff.mp h5 γ hγ
        have h7 := Finset.prod_ne_zero_iff.mp h6 i (Finset.mem_univ _)
        have h8 := Finset.prod_ne_zero_iff.mp h7 k (Finset.mem_range.mpr hk)
        rw [← hρdef, ← hT₀, if_pos hik] at h8
        have h9 := lt_of_plateau_ne_zero h8
        exact (abs_lt_of_sq_lt_sq' h9 (by linarith [hρR γ])).2.le
      have h4 : z'.1 l = Z.1 (e l + j₀) := by rw [h1 l, hZx]
      rwa [h4, dist_eq_norm]
    obtain ⟨γ, hγ, i, k, hk, hik⟩ := hplace l
    have hx : dist (z'.1 l) (y₀ (t l)) ≤ μ / 8 := by
      have h4 := dist_triangle (z'.1 l) (F.center γ i) (y₀ (t l))
      linarith [hR₀ γ hγ, hρR γ, hxγ γ hγ i k hk hik, hnearc l γ hγ i k hk hik]
    have hin : l ∉ A → z'.1 l ∈ (tetrahedronInterior v : Set Point) := fun hlA => by
      obtain ⟨γ', hγ', i', k', hk', hik', h5⟩ : Inter l := by
        by_contra h
        exact hlA ((hA l).mpr h)
      refine h5 (Metric.mem_closedBall.mpr ((hxγ γ' hγ' i' k' hk' hik').trans ?_))
      linarith [F.radius_le γ', hρR γ']
    have hoffl : l ∈ A → z'.1 l ∈ offFaces v {κ l} := fun hlA => by
      obtain ⟨γ', hγ', i', k', hk', hik', -, h5⟩ := hκ l hlA
      refine h5 (Metric.mem_closedBall.mpr ((hxγ γ' hγ' i' k' hk' hik').trans ?_))
      linarith [F.radius_le γ', hρR γ']
    have hθ : markTime z'.2 l = markTime zu.2 (e l) := h2 l
    have hθ' : |markTime z'.2 l - markTime s₁ (e l)| ≤ ρ / 64 := hθ ▸ htimes _
    have hnext : (if h : (l : ℕ) + 1 < n + 1 then markTime z'.2 ⟨l + 1, h⟩ else ∑ i, z'.2 i) =
        (if h : (l : ℕ) + 1 < n + 1 then markTime zu.2 (e ⟨l + 1, h⟩) else ∑ i, zu.2 i) := by
      split_ifs with h
      · exact h2 _
      · exact h3
    have hz'l := delay_eq_next z'.2 l
    rw [hnext, hθ] at hz'l
    have hd₀l : d₀ l = (if h : (l : ℕ) + 1 < n + 1 then markTime s₁ (e ⟨l + 1, h⟩) else T₀) -
        markTime s₁ (e l) := by
      change (if h : (l : ℕ) + 1 < n + 1 then t ⟨l + 1, h⟩ else a₀ + T₀) - t l = _
      split_ifs with h
      · simp only [t]
        ring
      · simp only [t]
        ring
    refine ⟨hx, hin, hoffl, ?_, ?_, hθ'⟩
    · rw [hz'l]
      refine sub_pos.mpr ?_
      split_ifs with h
      · exact markTime_lt hzupos (he (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      · exact (markTime_bounds hzupos _).2
    · rw [hz'l, hd₀l]
      have h4 := abs_le.mp (htimes (e l))
      have h5 : |(if h : (l : ℕ) + 1 < n + 1 then markTime zu.2 (e ⟨l + 1, h⟩) else ∑ i, zu.2 i) -
          (if h : (l : ℕ) + 1 < n + 1 then markTime s₁ (e ⟨l + 1, h⟩) else T₀)| ≤ ρ / 64 := by
        split_ifs with h
        · exact htimes _
        · exact htot
      have h6 := abs_le.mp h5
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h6.1, h6.2]
  -- balls around the ray stay off the faces that are not in the group of the passage
  have hshift (l : Fin (n + 1)) : dist (y₀ (t (l + 1))) (y₀ (t l)) ≤ d₀ l + ρ := by
    by_cases h : (l : ℕ) + 1 < n + 1
    · have h8 : l + 1 = ⟨l + 1, h⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt]
        rw [Fin.lt_def, Fin.val_last]
        omega
      have h9 : d₀ l = t (l + 1) - t l := by
        change next l - t l = _
        rw [show next l = t ⟨l + 1, h⟩ from dif_pos h, h8]
      refine (hlip _ _).trans ?_
      rw [abs_of_nonneg (by linarith [hd₀ l])]
      linarith
    · have h8 : l = Fin.last n := by
        apply Fin.ext
        have := l.isLt
        rw [Fin.val_last]
        omega
      have h9 : d₀ l = a₀ + T₀ - t l := by
        change next l - t l = _
        rw [show next l = a₀ + T₀ from dif_neg h]
      rw [show t (l + 1) = a₀ by rw [h8, Fin.last_add_one, ht0], ← hper₀ a₀]
      refine (hlip _ _).trans ?_
      have h10 := (hbounds l).2
      rw [abs_le]
      constructor <;> linarith [hd₀ l]
  have hroom (l : Fin (n + 1)) : Metric.closedBall (y₀ (t l)) (d₀ l + μ / 8 + 2 * (μ / 8)) ⊆
      offFaces v ((F.cell β).faces (c l)) := by
    intro x hx
    refine (F.cell β).room (c l) (Metric.mem_closedBall.mpr ?_)
    rw [← hμdef]
    obtain ⟨h1, h2⟩ := hc l
    have h3 := Metric.mem_closedBall.mp hx
    have h4 := dist_triangle4 x (y₀ (t l)) (y₀ (F.time β (c l))) (F.ray β (F.time β (c l)))
    have h5 := hlip (t l) (F.time β (c l))
    have h6 := hβy (c l)
    have h7 : |t l - F.time β (c l)| + d₀ l ≤
        (F.cell β).τ (c l).succ - (F.cell β).τ (c l).castSucc + 12 * ρ := by
      change _ + (next l - t l) ≤ _ - F.time β (c l) + 12 * ρ
      have h8 : d₀ l = next l - t l := rfl
      have h9 := hd₀ l
      rcases le_total (F.time β (c l)) (t l) with h10 | h10
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith)]
        linarith
    change dist x (F.ray β (F.time β (c l))) ≤ _
    linarith
  -- the balls of the marks lie in the sets of both neighbouring passages
  have hR' (l : Fin (n + 1)) : Metric.closedBall (y₀ (t l)) (μ / 8) ⊆
      offFaces v ((F.cell β).faces (c l)) :=
    (Metric.closedBall_subset_closedBall (by linarith [hd₀ l])).trans (hroom l)
  have hprev (l p : Fin (n + 1)) (hp : p + 1 = l) : Metric.closedBall (y₀ (t l)) (μ / 8) ⊆
      offFaces v ((F.cell β).faces (c p)) := by
    intro x hx
    refine hroom p (Metric.mem_closedBall.mpr ?_)
    have h1 := Metric.mem_closedBall.mp hx
    have h2 := hshift p
    rw [hp] at h2
    have h3 := dist_triangle x (y₀ (t l)) (y₀ (t p))
    linarith
  -- every face mark is at its face
  have hoff (l) (hl : l ∈ A) : ∃ q ∈ Metric.closedBall (y₀ (t l)) (μ / 8),
      bary v (κ l) q = 0 ∧ q ∈ offFaces v {κ l} := by
    obtain ⟨γ, hγ, i, k, hk, hik, h1, h2⟩ := hκ l hl
    have h3 := hnearc l γ hγ i k hk hik
    refine ⟨F.center γ i, Metric.mem_closedBall.mpr ?_, h1, h2 (Metric.mem_closedBall_self ?_)⟩
    · linarith [hR₀ γ hγ, hρR γ]
    · exact (F.cell γ).margin_pos.le
  -- the reduced weight is even in the face marks
  have hmirrorEven (l) (hl : l ∈ A) (z : MarkedPoint n) :
      (w' (update z.1 l (faceReflect v (κ l) (z.1 l)), z.2)) = w' z := by
    refine hsym (faceReflect v (κ l)) l (fun x => congrArg _ ?_) z
    obtain ⟨j, hj⟩ : ∃ j, j = e l + j₀ := ⟨_, rfl⟩
    have h1 (q : Point) : rotate (-j₀) (update x.1 (e l) q, x.2) =
        (update (rotate (-j₀) x).1 j q, (rotate (-j₀) x).2) := by
      refine Prod.ext (funext fun a => ?_) rfl
      change update x.1 (e l) q (a + -j₀) = update (fun b => x.1 (b + -j₀)) j q a
      by_cases h : a = j
      · subst h
        rw [update_self, hj, add_neg_cancel_right, update_self]
      · have h2 : a + -j₀ ≠ e l := fun h3 => h (by rw [hj, ← h3, neg_add_cancel_right])
        rw [update_of_ne h2, update_of_ne h]
    have h2 : (rotate (-j₀) x).1 j = x.1 (e l) := by
      change x.1 (j + -j₀) = _
      rw [hj, add_neg_cancel_right]
    obtain ⟨y, hy⟩ : ∃ y, y = rotate (-j₀) x := ⟨_, rfl⟩
    rw [← hy] at h2
    simp only [u, h1, ← hy, ← h2]
    by_cases hb : ∀ i, |y.2 i - s₀ i| ≤ ρ / (64 * (m + 1))
    swap
    · have h3 (x' : Fin (m + 1) → Point) : w (x', y.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hb (hρdef ▸ hbox (x', y.2) h)
      rw [h3, show w y = w (y.1, y.2) from rfl, h3, zero_mul, zero_mul]
    -- all places that see the mark are on the face
    have hjm : markTime s₀ (e l + j₀) = markTime s₀ j := by rw [hj]
    have hcenters (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2)) (k : ℕ) (hk : k < 8)
        (hik : |markTime s₀ j + (k : ℕ) * T₀ - F.time γ i| < 2 * ρ) :
        bary v (κ l) (F.center γ i) = 0 :=
      hfaceC l hl γ hγ i k hk (hjm ▸ hik)
    have hweight (γ : ι) (hγ : γ ∈ S) (i : Fin ((F.cell γ).size + 2))
        (h : nearWeight F.width (F.time γ i) y.2 j ≠ 0) : bary v (κ l) (F.center γ i) = 0 := by
      rw [← hρdef] at h
      obtain ⟨k, hk, h3⟩ := exists_near_of_nearWeight_ne_zero hρ h
      refine hcenters γ hγ i k hk ?_
      have h4 := abs_le.mp (hclose y.2 hb j k hk (F.time γ i))
      have h5 := abs_lt.mp h3
      rw [abs_lt]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    have hEeven : E (update y.1 j (faceReflect v (κ l) (y.1 j)), y.2) = E y :=
      F.near_mirror hv S s₀ y j (κ l) fun γ hγ i k hk hik =>
        hcenters γ hγ i k hk (by rwa [← hρdef, ← hT₀] at hik)
    obtain ⟨γ, hγ, i, k, hk, hik⟩ := hplace l
    rw [hjm] at hik
    have hc0 := hcenters γ hγ i k hk hik
    by_cases hfar : 8 * F.radius γ ≤ ‖y.1 j - F.center γ i‖
    · rw [hEeven, show E y = 0 by
        have h3 : E (update y.1 j (y.1 j), y.2) = 0 :=
          F.near_update_eq_zero y j (y.1 j) hγ i hk (by rwa [← hρdef, ← hT₀]) hfar
        rwa [update_eq_self] at h3, mul_zero, mul_zero]
    · rw [hEeven, heven j (κ l) y hweight ⟨γ, hγ, i, hc0, (not_le.mp hfar).le⟩]
  refine rapidDecay_of_gap_groups hv B hn (fun l => (F.cell β).group (c l))
    (fun l => (F.cell β).chamber (c l)) (fun l => (F.cell β).isChamber (c l))
    (fun l => (F.cell β).place (c l)) (fun l => offFaces v ((F.cell β).faces (c l)))
    (fun l => isOpen_offFaces _) (fun l => (F.cell β).agree (c l)) hw'
    (fun l => y₀ (t l)) (fun l => d₀ l + μ / 8) (R := μ / 8) (by positivity)
    (fun l => by have := hd₀ l; positivity) hroom (fun z' hz' l => ?_) A κ
    (fun z' hz' l hl => (hred z' hz' l).2.1 hl)
    (fun l _ p hp => hprev l p hp) (fun z' hz' l hl => (hred z' hz' l).2.2.1 hl) hoff
    hmirrorEven (fun γ z' hz' ν hu => ?_)
  · obtain ⟨h1, -, -, h3, h4, -⟩ := hred z' hz' l
    have h5 := abs_le.mp h4
    refine ⟨Metric.mem_closedBall.mpr h1, h3.le, by linarith [h5.2], ?_⟩
    refine hroom l (Metric.mem_closedBall.mpr ?_)
    have h6 := (hred z' hz' (l + 1)).1
    have h7 := hshift l
    have h8 := dist_triangle (z'.1 (l + 1)) (y₀ (t (l + 1))) (y₀ (t l))
    linarith
  -- no choice of group elements unfolds the first passage
  have hfirst (l : Fin (n + 1)) (hl : l < p') (g : ((F.cell β).group (c l)).Element) :
      ∃ g₀ : ((F.cell β).group 0).Element,
        imageMotion ((F.cell β).group (c l)) ((F.cell β).place (c l)) g =
          imageMotion ((F.cell β).group 0) ((F.cell β).place 0) g₀ := by
    have h1 : ∀ i, i = 0 → ∀ g : ((F.cell β).group i).Element, ∃ g₀,
        imageMotion ((F.cell β).group i) ((F.cell β).place i) g =
          imageMotion ((F.cell β).group 0) ((F.cell β).place 0) g₀ := by
      rintro i rfl g
      exact ⟨g, rfl⟩
    exact h1 _ (if_pos hl) g
  obtain ⟨g, hdist⟩ := exists_dist_of_unfoldsAlong ((F.cell β).group 0) ((F.cell β).place 0)
    (fun l => (F.cell β).group (c l)) (fun l => (F.cell β).place (c l)) z' γ ν hu p' hfirst
    (fun i => (hred z' hz' i).2.2.2.1.le)
  have hwin := (F.cell β).window g
  rw [← hμdef, ← hτ0, ← hτ1] at hwin
  have h0 := (hred z' hz' 0).1
  have hpx := (hred z' hz' p').1
  have hθ := abs_le.mp (hred z' hz' p').2.2.2.2.2
  have h1 : dist (z'.1 0) (F.ray β (F.time β 0)) ≤ μ / 8 + ρ + μ / 32 := by
    rw [ht0] at h0
    have h2 := dist_triangle4 (z'.1 0) (y₀ a₀) (y₀ (F.time β 0)) (F.ray β (F.time β 0))
    have h3 : dist (y₀ a₀) (y₀ (F.time β 0)) ≤ ρ :=
      (hlip _ _).trans ((show |a₀ - F.time β 0| ≤ ρ / 2 from hj₀).trans (by linarith))
    linarith [hβy 0]
  have h2 : dist (z'.1 p') (F.ray β (F.time β 1)) ≤ μ / 8 + 4 * ρ + μ / 32 := by
    have h3 := dist_triangle4 (z'.1 p') (y₀ (t p')) (y₀ (F.time β 1)) (F.ray β (F.time β 1))
    have h4 : dist (y₀ (t p')) (y₀ (F.time β 1)) ≤ 4 * ρ := by
      refine (hlip _ _).trans ?_
      rw [abs_le]
      constructor <;> linarith
    linarith [hβy 1]
  have h3 := dist_triangle4 (z'.1 0) (F.ray β (F.time β 0))
    (imageMotion ((F.cell β).group 0) ((F.cell β).place 0) g (F.ray β (F.time β 1)))
    (imageMotion ((F.cell β).group 0) ((F.cell β).place 0) g (z'.1 p'))
  rw [AffineIsometryEquiv.dist_map, dist_comm (F.ray β (F.time β 1)), hdist] at h3
  have h4 : t p' - a₀ = markTime s₁ (e p') := by
    simp only [t]
    ring
  linarith [hθ.1, ha₀.2]

end HearingTetrahedra.Wave.ImageEvaluation
