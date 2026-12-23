import HearingTetrahedra.Wave.OrbitCover.PlanarCoverWitness

/-! # Distinct orientations of a planar triangle

A reversal cannot be a shift: the three vertices have distinct chronological
visits in a period. The argument uses half-open phase representatives so
that passing through the period seam causes no endpoint ambiguity.
-/

noncomputable section

open Set
open HearingTetrahedra.TetraGram HearingTetrahedra.FourFacePaths
open HearingTetrahedra.FirstActive HearingTetrahedra.Rigidity
open PlanarHingeConfig
open HearingTetrahedra.Wave.PeriodicTrace HearingTetrahedra.Wave.ImageEvaluation

namespace HearingTetrahedra.Wave.OrbitCover

private theorem second_vertex_unique {y : Path} {a b c L : ℝ} (hy : LipschitzWith 1 y)
    (per : Function.Periodic y L) (hab : a < b) (hbc : b < c) (hca : c < a + L)
    (len : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L)
    (opp : y b ∉ segment ℝ (y c) (y a)) {t : ℝ} (ht : t ∈ Ico a (a + L))
    (hv : y t = y b) : t = b := by
  obtain ⟨e₁, e₂, e₃⟩ := cyclic_distances_eq hy per hab.le hbc.le hca.le len
  by_cases htb : t ≤ b
  · have e := (saturated_subdistances hy (t := t) ⟨ht.1, htb⟩ e₁).2
    rw [hv, dist_self] at e
    linarith
  · by_cases htc : t ≤ c
    · have e := (saturated_subdistances hy (t := t) ⟨(not_le.mp htb).le, htc⟩ e₂).1
      rw [hv, dist_self] at e
      linarith
    · have hm := saturated_leg_mem_segment hy hca (t := t) ⟨(not_le.mp htc).le, ht.2.le⟩ e₃
      rw [hv, per a] at hm
      exact (opp hm).elim

private theorem third_vertex_unique {y : Path} {a b c L : ℝ} (hy : LipschitzWith 1 y)
    (per : Function.Periodic y L) (hab : a < b) (hbc : b < c) (hca : c < a + L)
    (len : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L)
    (opp : y c ∉ segment ℝ (y a) (y b)) {t : ℝ} (ht : t ∈ Ico a (a + L))
    (hv : y t = y c) : t = c := by
  obtain ⟨e₁, e₂, e₃⟩ := cyclic_distances_eq hy per hab.le hbc.le hca.le len
  by_cases htb : t ≤ b
  · have hm := saturated_leg_mem_segment hy hab (t := t) ⟨ht.1, htb⟩ e₁
    rw [hv] at hm
    exact (opp hm).elim
  · by_cases htc : t ≤ c
    · have e := (saturated_subdistances hy (t := t) ⟨(not_le.mp htb).le, htc⟩ e₂).2
      rw [hv, dist_self] at e
      linarith
    · have e := (saturated_subdistances hy (t := t) ⟨(not_le.mp htc).le, ht.2.le⟩ e₃).1
      rw [hv, dist_self] at e
      linarith

private theorem reduce_to_period {L : ℝ} (hL : 0 < L) (a s : ℝ) :
    ∃ n : ℤ, s + (n : ℝ)*L ∈ Ico a (a+L) := by
  refine ⟨-⌊(s-a)/L⌋, ?_⟩
  have hlo := Int.floor_le ((s-a)/L)
  have hhi := Int.lt_floor_add_one ((s-a)/L)
  rw [le_div_iff₀ hL] at hlo
  rw [div_lt_iff₀ hL] at hhi
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The two chronological words of a positive three-leg ray yield disjoint
orientations without requiring the topology or any local ray classification. -/
theorem reverse_not_shift_of_triangle {y : Path} {a b c L : ℝ}
    (hy : LipschitzWith 1 y) (per : Function.Periodic y L)
    (hab : a < b) (hbc : b < c) (hca : c < a+L)
    (len : dist (y a) (y b) + dist (y b) (y c) + dist (y c) (y a) = L)
    (opp₁ : y a ∉ segment ℝ (y b) (y c)) (opp₂ : y b ∉ segment ℝ (y c) (y a))
    (opp₃ : y c ∉ segment ℝ (y a) (y b)) (s : ℝ) :
    timeShift y s ≠ reversePath y := by
  intro hs
  have hL : 0 < L := by linarith
  have hval (k : ℝ) : y (-k+s) = y k := by
    have he := DFunLike.congr_fun hs (-k)
    change y (-k+s) = y (-(-k)) at he
    simpa only [neg_neg] using he
  obtain ⟨n, hn⟩ := reduce_to_period hL a (-a+s)
  have he : -a+s+(n : ℝ)*L = a := by
    refine first_vertex_unique hy per hab hbc hca len opp₁ hn ?_
    exact (per.int_mul n _).trans (hval a)
  have href (k : ℝ) : y (2*a+L-k) = y k := by
    calc
      y (2*a+L-k) = y ((-k+s)+((n+1 : ℤ) : ℝ)*L) := by
        congr 1
        push_cast
        linarith
      _ = y (-k+s) := per.int_mul (n+1) _
      _ = y k := hval k
  have hbmem : 2*a+L-b ∈ Ico a (a+L) := ⟨by linarith, by linarith⟩
  have hcmem : 2*a+L-c ∈ Ico a (a+L) := ⟨by linarith, by linarith⟩
  have hb := second_vertex_unique hy per hab hbc hca len opp₂ hbmem (href b)
  have hc := third_vertex_unique hy per hab hbc hca len opp₃ hcmem (href c)
  linarith

end HearingTetrahedra.Wave.OrbitCover
