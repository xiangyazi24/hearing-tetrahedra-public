import HearingTetrahedra.CrossMoment.OUAnnularCutoff
import HearingTetrahedra.CrossMoment.OUGuardDiagonal

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HearingTetrahedra.CrossMoment.OUModeExhaustion
open OUStopped OUWedgeGenerator OUExitLimit

/-- Signed distance coordinates used by the sampled killing rule. -/
def depth (th : ℝ) (x : Plane) : ℝ :=
  min ‖coord x‖ (min (x 0) (Real.sin th * x 1 - Real.cos th * x 0))

/-- Shrinking both face gates and the inner radial gate gives exactly
the guard used in the first-observed-exit estimate. -/
def safe (th a b : ℝ) : Set Plane := {x | a < depth th x ∧ ‖coord x‖ < b}

theorem coord_continuous : Continuous coord := by unfold coord; fun_prop

theorem depth_continuous (th : ℝ) : Continuous (depth th) := by
  unfold depth
  exact coord_continuous.norm.min ((continuous_apply 0).min (by fun_prop))

theorem safe_measurable (th a b : ℝ) : MeasurableSet (safe th a b) :=
  (isOpen_lt continuous_const (depth_continuous th)).measurableSet.inter
    (isOpen_lt coord_continuous.norm continuous_const).measurableSet

theorem safe_live (th a b : ℝ) (ha : 0 ≤ a) : safe th a b ⊆ OUAnnularCutoff.live th a b := by
  rintro x ⟨hx,hb⟩
  rcases lt_min_iff.mp hx with ⟨hr,hf⟩
  obtain ⟨h0,h1⟩ := lt_min_iff.mp hf
  exact ⟨⟨ha.trans_lt h0,ha.trans_lt h1⟩,hr,hb⟩

private theorem restrictJets {D E : Set Plane} {lam R L M : ℝ} {f g H}
    (b : GuardJets D lam R L M f g H) (sub : E ⊆ D) : GuardJets E lam R L M f g H where
  radius x hx := b.radius x (sub hx)
  value x hx := b.value x (sub hx)
  driftBound x hx := b.driftBound x (sub hx)
  radialBound x hx := b.radialBound x (sub hx)
  traceBound x hx := b.traceBound x (sub hx)
  generator x hx := b.generator x (sub hx)
  remainder x hx := b.remainder x (sub hx)

/-- Physical duration of a step on the normalized dyadic mesh. -/
def step (T : ℝ) (n : ℕ) : ℝ := T / ((2^n : ℕ) : ℝ)

theorem count_step (T : ℝ) (n : ℕ) : ((2^n : ℕ) : ℝ) * step T n = T := by
  have hd : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold step; field_simp

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps he
  obtain ⟨N,hN⟩ := width_lt_eventually he
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ width n by unfold width; positivity)] using hN n hn

theorem step_zero (T : ℝ) : Tendsto (step T) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=T) (f := (atTop : Filter ℕ))).mul width_zero
  rw [mul_zero] at h
  exact h.congr (fun n => by simp [step,width,div_eq_mul_inv])

theorem weight_pow (T lam : ℝ) (n : ℕ) :
    (Real.exp (lam * step T n))^(2^n : ℕ) = Real.exp (lam*T) := by
  rw [← Real.exp_nat_mul]
  apply congrArg Real.exp
  calc _ = lam * (((2^n : ℕ) : ℝ) * step T n) := by ring
       _ = _ := by rw [count_step]

/-- A diagonal of tests with one uniform-in-space grid inequality.
Only the fixed-guard Taylor error is diagonalized; no path or starting
point enters this choice. -/
structure Exhaustion (th m : ℝ) (j : ℕ) (T : ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  f : ℕ → Plane → ℝ
  err : ℕ → ℝ
  apos : ∀ n, 0 < a n
  azero : Tendsto a atTop (𝓝 0)
  binfty : Tendsto b atTop atTop
  ezero : Tendsto err atTop (𝓝 0)
  cut : ∀ n, OUAnnularCutoff.CutoffData (OUAnnularCutoff.guard th (a n) (b n)) m j (f n)
  bound : ∀ᶠ n : ℕ in atTop, ∀ x : Plane,
    let D := safe th (a n) (b n)
    let lam := m + 2*(j:ℝ)
    |evolve D (step T n) (Real.exp (lam*step T n)) (D.indicator (f n)) (2^n) x - f n x| ≤
      err n + Real.exp (lam*T) * evolve D (step T n) 1
        (Dᶜ.indicator (fun y => |f n y|)) (2^n) x

noncomputable def build {th m T : ℝ} (hth : 0 < th) (hpi : th < Real.pi)
    (hm : 0 ≤ m) (hT : 0 ≤ T) (j : ℕ) : Exhaustion th m j T := by
  classical
  let b : ℕ → ℝ := fun k => (k:ℝ)+2
  have hpos (k : ℕ) : 0 < width k := by unfold width; positivity
  have htop : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨N,hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    dsimp only [b]; linarith
  choose f L M cut test hL hM jets using fun k : ℕ =>
    OUAnnularCutoff.annular_data (b:=b k) hth hpi (hpos k) m j
  let lam := m + 2*(j:ℝ)
  let cost := fun k => compensationCost lam (max (b k) 0) (L k) (M k)
  let err := fun k n => T * Real.exp (lam*T) * cost k * Real.sqrt (step T n)
  have hz (k : ℕ) : Tendsto (err k) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp (step_zero T)
    simpa [err] using (tendsto_const_nhds (x:=T * Real.exp (lam*T) * cost k)).mul hs
  choose idx _hmono hi he using OUGuardDiagonal.slow_guard_diagonal err hz
  have hl : 0 ≤ lam := by dsimp [lam]; positivity
  have lim2 : Tendsto (fun n => 2*step T n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul (step_zero T)
  have limL : Tendsto (fun n => lam*step T n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=lam)).mul (step_zero T)
  refine ⟨width ∘ idx,b ∘ idx,f ∘ idx,fun n => err (idx n) n,fun n => hpos _,
    width_zero.comp hi,htop.comp hi,he,fun n => cut _,?_⟩
  filter_upwards [lim2.eventually_lt_const (by norm_num : (0:ℝ)<1),
    limL.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n h2 hLh
  intro x
  let k := idx n
  let D := safe th (width k) (b k)
  have hstep : 0 ≤ step T n := div_nonneg hT (by positivity)
  have raw := compensated_grid_killed (safe_measurable th (width k) (b k)) hstep h2.le hl
    hLh.le (le_max_right _ _) (hL k) (hM k) (test k)
    (restrictJets (jets k) (safe_live th (width k) (b k) (hpos k).le)) (2^n) x
  change |evolve D (step T n) (Real.exp (lam*step T n)) (D.indicator (f k)) (2^n) x - f k x| ≤
    err k n + Real.exp (lam*T) * evolve D (step T n) 1
      (Dᶜ.indicator (fun y => |f k y|)) (2^n) x
  rw [weight_pow T lam n] at raw
  convert raw using 1; dsimp [err,cost,lam,D];
    first | rfl | linear_combination (-(Real.exp ((m+2*(j:ℝ))*T) * compensationCost (m+2*(j:ℝ)) (max (b k) 0) (L k) (M k) * Real.sqrt (step T n))) * (count_step T n)

end HearingTetrahedra.CrossMoment.OUModeExhaustion
