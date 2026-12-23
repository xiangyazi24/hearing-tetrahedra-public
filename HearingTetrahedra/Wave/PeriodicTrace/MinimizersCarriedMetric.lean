import HearingTetrahedra.Wave.PeriodicTrace.MinimizersCarriedContacts
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Metric traversals of first-active contact triangles

A 1-Lipschitz periodic path whose three ordered contact distances add to its period must
traverse every leg at exact metric speed. Two such traversals of the same ordered triangle
differ only by a time shift, including the degenerate legs of a retraced contact.
-/
noncomputable section

open Filter Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FirstActive
open HearingTetrahedra.Rigidity

namespace HearingTetrahedra.Wave.PeriodicTrace

/-- A path traverses one chord at exact metric speed on a time interval. -/
def MetricArc (y : Path) (A B : Point) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, y t ∈ segment ℝ A B ∧ dist A (y t) = t-a ∧ dist (y t) B = b-t

/-- A periodic path traverses all three chords of a contact triangle at exact
metric speed, with its three contact times in the specified order. -/
def MetricTrianglePath (y : Path) (L : ℝ) (q : Triple) : Prop :=
  ∃ t₀ t₁ t₂ : ℝ, t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₀ + L ∧
    y t₀ = q.1 ∧ y t₁ = q.2.1 ∧ y t₂ = q.2.2 ∧
    MetricArc y q.1 q.2.1 t₀ t₁ ∧ MetricArc y q.2.1 q.2.2 t₁ t₂ ∧
    MetricArc y q.2.2 q.1 t₂ (t₀+L)

/-- The distance bound supplied by a 1-Lipschitz spatial path. -/
theorem dist_le_of_lipschitz {y : Path} (h : LipschitzWith 1 y) (a b : ℝ) :
    dist (y a) (y b) ≤ |a-b| := by
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using h.dist_le_mul a b

/-- Reversal preserves the 1-Lipschitz bound. -/
theorem lipschitz_reversePath {y : Path} (h : LipschitzWith 1 y) :
    LipschitzWith 1 (reversePath y) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [reversePath,ContinuousMap.coe_mk,dist_neg_neg,NNReal.coe_one,one_mul] using
    h.dist_le_mul (-a) (-b)

/-- A Lipschitz arc whose endpoint distance is its elapsed time is a metric arc. -/
theorem metricArc_of_lipschitz {y : Path} (h : LipschitzWith 1 y)
    {A B : Point} {a b : ℝ} (ha : y a = A) (hb : y b = B)
    (hd : dist A B = b-a) : MetricArc y A B a b := by
  intro t ht
  have h₁ : dist A (y t) ≤ t-a := by
    have H := dist_le_of_lipschitz h a t
    rw [ha] at H
    have he : |a-t| = t-a := by rw [abs_of_nonpos (by linarith [ht.1])]; ring
    rwa [he] at H
  have h₂ : dist (y t) B ≤ b-t := by
    have H := dist_le_of_lipschitz h t b
    rw [hb] at H
    have he : |t-b| = b-t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
    rwa [he] at H
  have he : dist A (y t) + dist (y t) B = dist A B := by
    linarith [dist_triangle A (y t) B]
  have e₁ : dist A (y t) = t-a := by linarith
  have e₂ : dist (y t) B = b-t := by linarith
  exact ⟨mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp he),e₁,e₂⟩

/-- The perimeter equality forces every arc of a 1-Lipschitz periodic path to
be a metric arc. -/
theorem metricTrianglePath_of_lipschitz {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) (h : LipschitzWith 1 y)
    (hq : OrderedVisits y L q) (hp : trianglePerimeter q = L) :
    MetricTrianglePath y L q := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2⟩ := hq
  have b₁ : dist q.1 q.2.1 ≤ t₁-t₀ := by
    rw [← h0,← h1]
    have H := dist_le_of_lipschitz h t₀ t₁
    have he : |t₀-t₁| = t₁-t₀ := by rw [abs_of_nonpos (by linarith)]; ring
    rwa [he] at H
  have b₂ : dist q.2.1 q.2.2 ≤ t₂-t₁ := by
    rw [← h1,← h2]
    have H := dist_le_of_lipschitz h t₁ t₂
    have he : |t₁-t₂| = t₂-t₁ := by rw [abs_of_nonpos (by linarith)]; ring
    rwa [he] at H
  have b₃ : dist q.2.2 q.1 ≤ t₀+L-t₂ := by
    rw [← h2,← (hy t₀).trans h0]
    have H := dist_le_of_lipschitz h t₂ (t₀+L)
    have he : |t₂-(t₀+L)| = t₀+L-t₂ := by rw [abs_of_nonpos (by linarith)]; ring
    rwa [he] at H
  have e₁ : dist q.1 q.2.1 = t₁-t₀ := by
    dsimp only [trianglePerimeter] at hp
    linarith [dist_nonneg (x := q.1) (y := q.2.1)]
  have e₂ : dist q.2.1 q.2.2 = t₂-t₁ := by
    dsimp only [trianglePerimeter] at hp
    linarith [dist_nonneg (x := q.2.1) (y := q.2.2)]
  have e₃ : dist q.2.2 q.1 = t₀+L-t₂ := by
    dsimp only [trianglePerimeter] at hp
    linarith [dist_nonneg (x := q.2.2) (y := q.1)]
  exact ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2,
    metricArc_of_lipschitz h h0 h1 e₁,
    metricArc_of_lipschitz h h1 h2 e₂,
    metricArc_of_lipschitz h h2 ((hy t₀).trans h0) e₃⟩

/-- A periodic metric traversal has the period as its contact perimeter. -/
theorem trianglePerimeter_of_metricTrianglePath {y : Path} {L : ℝ} {q : Triple}
    (hy : Function.Periodic y L) (h : MetricTrianglePath y L q) :
    trianglePerimeter q = L := by
  obtain ⟨t₀,t₁,t₂,h01,h12,h20,h0,h1,h2,haA,haB,haC⟩ := h
  have e₁ : dist q.1 q.2.1 = t₁-t₀ := by
    have e := (haA t₁ ⟨h01,le_rfl⟩).2.1
    rw [h1] at e
    exact e
  have e₂ : dist q.2.1 q.2.2 = t₂-t₁ := by
    have e := (haB t₂ ⟨h12,le_rfl⟩).2.1
    rw [h2] at e
    exact e
  have e₃ : dist q.2.2 q.1 = t₀+L-t₂ := by
    have e := (haC (t₀+L) ⟨h20,le_rfl⟩).2.1
    rw [(hy t₀).trans h0] at e
    exact e
  dsimp only [trianglePerimeter]
  linarith

/-- Every point of a metric arc is the `lineMap` point at its elapsed fraction. -/
theorem metricArc_eq_lineMap {y : Path} {A B : Point} {a b : ℝ}
    (h : MetricArc y A B a b) (hab : a ≤ b) (hd : dist A B = b-a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t = AffineMap.lineMap A B ((t-a)/(b-a)) := by
  by_cases hAB : A = B
  · subst B
    have hba : b = a := by
      have hz : b-a = 0 := by simpa using hd.symm
      linarith
    have hta : t = a := by linarith [ht.1,ht.2,hba]
    subst b
    subst t
    have hy : y a = A := by
      symm
      apply dist_eq_zero.mp
      simpa using (h a ⟨le_rfl,le_rfl⟩).2.1
    simp [hy]
  · have hp : 0 < b-a := by
      have hd' : 0 < dist A B := dist_pos.mpr hAB
      linarith
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (r := (t-a)/(b-a))
    · rw [(h t ht).2.1,hd]
      field_simp [hp.ne']
    · rw [(h t ht).2.2,hd]
      field_simp [hp.ne'] ; ring

/-- Two metric traversals of the same ordered triangle differ by a time shift. -/
theorem metricTrianglePath_eq_shift {y z : Path} {L : ℝ} {q : Triple}
    (hy : MetricTrianglePath y L q) (hz : MetricTrianglePath z L q)
    (hyp : Function.Periodic y L) (hzp : Function.Periodic z L) (hL : 0 < L) :
    ∃ c : ℝ, z = shiftPath y c := by
  obtain ⟨a₀,a₁,a₂,ha01,ha12,ha20,ya0,ya1,ya2,haA,haB,haC⟩ := hy
  obtain ⟨b₀,b₁,b₂,hb01,hb12,hb20,zb0,zb1,zb2,hbA,hbB,hbC⟩ := hz
  have hda : dist q.1 q.2.1 = a₁-a₀ := by
    have h := (haA a₁ ⟨ha01,le_rfl⟩).2.1
    rw [ya1] at h
    exact h
  have hdb : dist q.1 q.2.1 = b₁-b₀ := by
    have h := (hbA b₁ ⟨hb01,le_rfl⟩).2.1
    rw [zb1] at h
    exact h
  have hda' : dist q.2.1 q.2.2 = a₂-a₁ := by
    have h := (haB a₂ ⟨ha12,le_rfl⟩).2.1
    rw [ya2] at h
    exact h
  have hdb' : dist q.2.1 q.2.2 = b₂-b₁ := by
    have h := (hbB b₂ ⟨hb12,le_rfl⟩).2.1
    rw [zb2] at h
    exact h
  have hd1 : a₁-a₀ = b₁-b₀ := hda.symm.trans hdb
  have hd2 : a₂-a₁ = b₂-b₁ := hda'.symm.trans hdb'
  have hdaC : dist q.2.2 q.1 = a₀+L-a₂ := by
    have h := (haC (a₀+L) ⟨ha20,le_rfl⟩).2.1
    rw [(hyp a₀).trans ya0] at h
    exact h
  have hdbC : dist q.2.2 q.1 = b₀+L-b₂ := by
    have h := (hbC (b₀+L) ⟨hb20,le_rfl⟩).2.1
    rw [(hzp b₀).trans zb0] at h
    exact h
  let c := a₀-b₀
  have hc0 : a₀ = b₀+c := by dsimp [c]; ring
  have hc1 : a₁ = b₁+c := by dsimp [c] at hd1 ⊢; linarith
  have hc2 : a₂ = b₂+c := by dsimp [c] at hd2 ⊢; linarith
  have hcL : a₀+L = b₀+L+c := by dsimp [c]; ring
  have hfund {u : ℝ} (hu : u ∈ Icc b₀ (b₀+L)) : z u = y (u+c) := by
    by_cases hu1 : u ≤ b₁
    · have hzline := metricArc_eq_lineMap hbA hb01 hdb ⟨hu.1,hu1⟩
      have hyline := metricArc_eq_lineMap haA ha01 hda
        (t := u+c) ⟨by linarith [hc0,hu.1],by linarith [hc1,hu1]⟩
      rw [hzline,hyline,hc0,hc1]
      congr 2 <;> ring
    · have hu1' : b₁ ≤ u := le_of_not_ge hu1
      by_cases hu2 : u ≤ b₂
      · have hzline := metricArc_eq_lineMap hbB hb12 hdb' ⟨hu1',hu2⟩
        have hyline := metricArc_eq_lineMap haB ha12 hda'
          (t := u+c) ⟨by linarith [hc1,hu1'],by linarith [hc2,hu2]⟩
        rw [hzline,hyline,hc1,hc2]
        congr 2 <;> ring
      · have hu2' : b₂ ≤ u := le_of_not_ge hu2
        have hzline := metricArc_eq_lineMap hbC hb20 hdbC ⟨hu2',hu.2⟩
        have hyline := metricArc_eq_lineMap haC ha20 hdaC
          (t := u+c) ⟨by linarith [hc2,hcL,hu2'],by linarith [hcL,hu.2]⟩
        rw [hzline,hyline,hc2,hcL]
        congr 2 <;> ring
  refine ⟨c,ContinuousMap.ext fun u => ?_⟩
  let k := toIcoDiv hL b₀ u
  let r := toIcoMod hL b₀ u
  have hr : r ∈ Ico b₀ (b₀+L) := toIcoMod_mem_Ico hL b₀ u
  have hf := hfund (show r ∈ Icc b₀ (b₀+L) from ⟨hr.1,hr.2.le⟩)
  have hrdef : r = u-k • L := rfl
  have hzr : z r = z u := by
    rw [hrdef]
    exact hzp.sub_zsmul_eq k
  have hyr : y (r+c) = y (u+c) := by
    rw [show r+c = (u+c)-k • L by rw [hrdef]; ring]
    exact hyp.sub_zsmul_eq k
  change z u = y (u+c)
  calc
    z u = z r := hzr.symm
    _ = y (r+c) := hf
    _ = y (u+c) := hyr

end HearingTetrahedra.Wave.PeriodicTrace
