import HearingTetrahedra.CrossMoment.BrownianDyadicBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace HearingTetrahedra.CrossMoment.BrownianDyadicPath

def grid (n i : ℕ) : ℝ≥0 := (i:ℝ≥0)/(16:ℝ≥0)^n
def slot (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ)*(16:ℝ)^n⌋₊
def sample (f : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) := f (grid n (slot n t))
def edgeOK (f : ℝ≥0 → ℝ) (K : ℕ) (A : ℝ) : Prop := ∀ n i, i<K*16^n →
  |f (grid n (i+1))-f (grid n i)| ≤ A*(1/2:ℝ)^n

theorem slot_lo (n : ℕ) (t : ℝ≥0) : (slot n t:ℝ) ≤ (t:ℝ)*16^n := Nat.floor_le (by positivity)
theorem slot_hi (n : ℕ) (t : ℝ≥0) : (t:ℝ)*16^n < (slot n t:ℝ)+1 := Nat.lt_floor_add_one _
theorem grid_coe (n i : ℕ) : ((grid n i:ℝ≥0):ℝ)=(i:ℝ)/16^n := by simp [grid]

theorem slot_bound {n K : ℕ} {t : ℝ≥0} (ht : (t:ℝ)<K) : slot n t < K*16^n := by
  have h := (slot_lo n t).trans_lt (mul_lt_mul_of_pos_right ht (show 0<(16:ℝ)^n by positivity))
  exact_mod_cast h

theorem slot_child (n : ℕ) (t : ℝ≥0) : 16*slot n t ≤ slot (n+1) t ∧ slot (n+1) t<16*slot n t+16 := by
  have a := slot_lo n t; have b := slot_hi n t
  have c := slot_lo (n+1) t; have d := slot_hi (n+1) t
  rw [pow_succ] at c d
  constructor
  · have h : (16:ℝ)*(slot n t:ℝ)< (slot (n+1) t:ℝ)+1 := by linarith
    have : 16*slot n t < slot (n+1) t+1 := by exact_mod_cast h
    omega
  · have h : (slot (n+1) t:ℝ)<16*(slot n t:ℝ)+16 := by linarith
    exact_mod_cast h

theorem same_grid (n i : ℕ) : grid (n+1) (16*i)=grid n i := by
  apply NNReal.eq; rw [grid_coe,grid_coe,pow_succ]; push_cast; field_simp

theorem mesh_error (n : ℕ) (t : ℝ≥0) :
    (nndist ((grid n (slot n t):ℝ≥0):ℝ) (t:ℝ):ℝ) ≤ (1/16:ℝ)^n := by
  rw [coe_nndist,Real.dist_eq,grid_coe,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr (slot_lo n t)))]
  rw [one_div,inv_pow,← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp [show (16:ℝ)^n≠0 by positivity]
  linarith [slot_hi n t]

theorem adjacent_dist (n i : ℕ) : (nndist ((grid n (i+1):ℝ≥0):ℝ) ((grid n i:ℝ≥0):ℝ):ℝ) ≤ (1/16:ℝ)^n := by
  rw [coe_nndist,Real.dist_eq,grid_coe,grid_coe]; push_cast
  rw [←sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity),div_pow,one_pow]

private theorem walk (f : ℕ → ℝ) {L : ℕ} {C : ℝ} (hf : ∀ i, i<L → |f (i+1)-f i|≤C)
    (i d : ℕ) (hd : i+d≤L) : |f (i+d)-f i| ≤ (d:ℝ)*C := by
  induction d with
  | zero => simp
  | succ d ih =>
    have H := hf (i+d) (by omega)
    have H' := ih (by omega)
    have tri := abs_add_le (f (i+d+1)-f (i+d)) (f (i+d)-f i)
    rw [sub_add_sub_cancel] at tri
    have e : i+(d+1) = i+d+1 := rfl
    rw [e]
    push_cast
    linarith

theorem step_dist {f : ℝ≥0 → ℝ} {K : ℕ} {A : ℝ} (hA : 0≤A) (h : edgeOK f K A)
    {t : ℝ≥0} (ht : (t:ℝ)<K) (n : ℕ) :
    dist (sample f t n) (sample f t (n+1)) ≤ (16*A)*(1/2:ℝ)^n := by
  let i := 16*slot n t
  let d := slot (n+1) t-i
  have H := slot_child n t
  have e : i+d=slot (n+1) t := by dsimp [i,d]; omega
  have hd : d≤16 := by dsimp [i,d]; omega
  have hL : i+d≤K*16^(n+1) := by rw [e]; exact (slot_bound ht).le
  have hx := walk (fun j => f (grid (n+1) j)) (h (n+1)) i d hL
  rw [e] at hx
  dsimp only [i] at hx
  rw [same_grid] at hx
  have hd' : (d:ℝ)≤16 := by exact_mod_cast hd
  rw [Real.dist_eq,abs_sub_comm]; change |f (grid (n+1) (slot (n+1) t))-f (grid n (slot n t))| ≤ _
  apply hx.trans
  calc
    _ ≤ 16*(A*(1/2:ℝ)^(n+1)) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ ≤ _ := by rw [pow_succ]; nlinarith [mul_nonneg hA (show 0≤(1/2:ℝ)^n by positivity)]

/-- Values at near dates have equal or adjacent indices at the chosen level. -/
theorem near_dist {f : ℝ≥0 → ℝ} {K : ℕ} {A : ℝ} (hA : 0≤A) (h : edgeOK f K A)
    {s t : ℝ≥0} (hs : (s:ℝ)<K) (ht : (t:ℝ)<K) (n : ℕ) (hd : dist s t < 1/(16:ℝ)^n) :
    dist (sample f s n) (sample f t n) ≤ A*(1/2:ℝ)^n := by
  wlog hst : s≤t generalizing s t
  · rw [dist_comm]; exact this ht hs (by simpa [dist_comm] using hd) (le_of_not_ge hst)
  have hst' : (s:ℝ)≤t := by exact_mod_cast hst
  have hsign : (t:ℝ)-(s:ℝ) < 1/(16:ℝ)^n := by
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst')] at hd; linarith
  have hint := (lt_div_iff₀ (show 0<(16:ℝ)^n by positivity)).mp hsign
  have hf := slot_lo n t
  have hh := slot_hi n s
  have hx : (slot n t:ℝ)<(slot n s:ℝ)+2 := by nlinarith
  have h2 : slot n t<slot n s+2 := by exact_mod_cast hx
  have hmon : slot n s≤slot n t := Nat.floor_mono (mul_le_mul_of_nonneg_right hst' (by positivity))
  rcases (show slot n t=slot n s ∨ slot n t=slot n s+1 by omega) with he | he
  · simpa only [sample,he,dist_self] using mul_nonneg hA (by positivity : 0 ≤ (1/2 : ℝ)^n)
  · rw [Real.dist_eq,abs_sub_comm]; simpa only [sample,he] using h n (slot n s) (slot_bound hs)

/-- Limit of the floor samples: the definition is global on the half-line. -/
def extendPath (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop (sample f t)

theorem samples_tendsto {f : ℝ≥0 → ℝ} {K : ℕ} {A : ℝ} (hA : 0≤A) (h : edgeOK f K A)
    {t : ℝ≥0} (ht : (t:ℝ)<K) : Tendsto (sample f t) atTop (𝓝 (extendPath f t)) :=
  (cauchySeq_of_le_geometric (1/2:ℝ) (16*A) (by norm_num) (step_dist hA h ht)).tendsto_limUnder

theorem limit_dist {f : ℝ≥0 → ℝ} {K : ℕ} {A : ℝ} (hA : 0≤A) (h : edgeOK f K A)
    {t : ℝ≥0} (ht : (t:ℝ)<K) (n : ℕ) :
    dist (sample f t n) (extendPath f t) ≤ 32*A*(1/2:ℝ)^n := by
  have hh := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) (16*A) (by norm_num) (step_dist hA h ht) (samples_tendsto hA h ht) n
  rw [show 16*A*(1/2:ℝ)^n/(1-1/2) = 32*A*(1/2:ℝ)^n by ring] at hh
  exact hh

/-- Locally simultaneous summable mesh increments give a continuous path. -/
theorem continuous_extend {f : ℝ≥0 → ℝ}
    (H : ∀ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ edgeOK f K A) : Continuous (extendPath f) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt ((t : ℝ)+1)
  obtain ⟨A,hA,h⟩ := H K
  have ht : (t : ℝ) < K := by linarith
  have hdec : Tendsto (fun n : ℕ => (65*A)*(1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := (65*A))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hdec.eventually (Iio_mem_nhds hε))
  refine ⟨min 1 (1/(16 : ℝ)^N), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs
  have hs1 : dist s t < 1 := hs.trans_le (min_le_left _ _)
  have hsD : dist s t < 1/(16 : ℝ)^N := hs.trans_le (min_le_right _ _)
  have hsK : (s : ℝ) < K := by
    rw [NNReal.dist_eq] at hs1
    have hh := (abs_lt.mp hs1).2
    linarith
  have ha := limit_dist hA h hsK N
  have hb := limit_dist hA h ht N
  have hm := near_dist hA h hsK ht N hsD
  have htri := calc
    dist (extendPath f s) (extendPath f t) ≤ dist (extendPath f s) (sample f s N) + dist (sample f s N) (extendPath f t) := dist_triangle _ _ _
    _ ≤ dist (extendPath f s) (sample f s N) + (dist (sample f s N) (sample f t N) + dist (sample f t N) (extendPath f t)) := add_le_add le_rfl (dist_triangle _ _ _)
  rw [dist_comm (extendPath f s) (sample f s N)] at htri
  have hsmall : 65*A*(1/2 : ℝ)^N < ε := hN N le_rfl
  linarith

end HearingTetrahedra.CrossMoment.BrownianDyadicPath
