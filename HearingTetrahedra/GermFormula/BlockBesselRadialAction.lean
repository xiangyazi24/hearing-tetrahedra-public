import HearingTetrahedra.GermFormula.BlockBesselAngularSection

/-! # True radial eigenmode action of a Bessel section

The physical half power travels through the transform. The Gamma factors
cancel *after* the monomial integration; the remaining finite triangular
matrix acts diagonally on the monic polynomial. -/
noncomputable section
namespace HearingTetrahedra.GermFormula.BlockAmplitude
open Real Set MeasureTheory
open CrossMoment OUPolynomial OUProductDensity
open scoped BigOperators ENNReal

/-- The integrand of a monomial moment of the radial Bessel kernel. -/
def radialMomentIntegrand (a b x m : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  (exp (-(a^2*x)/b)/b)*exp (-y/b) * regularCoefficient m (2*a*sqrt x*sqrt y/b) *
    (y^(m/2)*y^j)

private theorem halfPow (x m : ℝ) (hx : 0≤x) : (sqrt x)^m=x^(m/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx];congr 1;ring

private theorem monomial_expand (a b x m : ℝ) (j : ℕ) {y : ℝ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) :
    radialMomentIntegrand a b x m j y =
      (exp (-(a^2*x)/b)/b * (a*sqrt x/b)^m) *
        ∑' n : ℕ, radialMonomialTerm m ((a*sqrt x/b)^2) (1/b) j n y := by
  let A := a*sqrt x/b
  have hA : 0<A := by dsimp [A];positivity
  have arg : 2*a*sqrt x*sqrt y/b/2=A*sqrt y := by dsimp [A];ring
  have half := halfPow y m hy.le
  have yp : ∀ n : ℕ, y^(m+((n+j:ℕ):ℝ))=(sqrt y)^m * y^(m/2) * y^n * y^j := by
    intro n
    rw [Real.rpow_add hy,Real.rpow_natCast,pow_add,half,← Real.rpow_add hy]
    rw [show m/2+m/2=m by ring];ring
  have yh (n : ℕ) : ((A*sqrt y)^2)^n=(A^2)^n*y^n := by
    rw [mul_pow,sq_sqrt hy.le,mul_pow]
  have e : -(1/b*y) = -y/b := by ring
  unfold radialMomentIntegrand regularCoefficient
  rw [arg,Real.mul_rpow hA.le (sqrt_nonneg _)]
  simp_rw [← tsum_mul_left,← tsum_mul_right,radialMonomialTerm,yp,yh,e]
  apply tsum_congr;intro n
  simp only [A]
  ring

private theorem finite_terms (a b x m : ℝ) (j i : ℕ) (hi : i≤j) (ha : 0<a)
    (hb : 0<b) (hx : 0<x) :
    (exp (-(a^2*x)/b)/b*(a*sqrt x/b)^m) * b^(m+(j:ℝ)+1) *
      exp ((a^2*x)/b) *
      ((j.choose i:ℝ) * (radialWeight m j/radialWeight m i) * ((a^2*x)/b)^i) =
    (a^m*x^(m/2)) * (radialTransitionCoeff m b (a^2) i (j-i) * x^i) := by
  have add : i+(j-i)=j := by omega
  have hbp : b^j=b^i*b^(j-i) := by rw [←pow_add,add]
  have hA : (a*sqrt x/b)^m = a^m*x^(m/2)/b^m := by
    rw [Real.div_rpow (by positivity) hb.le,Real.mul_rpow ha.le (sqrt_nonneg _),halfPow _ _ hx.le]
  have hp : b^(m+(j:ℝ)+1)=b^m*b^j*b := by rw [rpow_add hb,rpow_add hb,rpow_one,rpow_natCast]
  rw [radialTransitionCoeff,add,hA,hp,neg_div,exp_neg,div_pow,mul_pow,hbp]
  field_simp [hb.ne',(Real.rpow_pos_of_pos hb m).ne',(exp_pos _).ne']

/-- The monomial moments of the radial Bessel kernel are finite triangular sums. -/
theorem radialMoment_action {a b x m : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x)
    (hm : -1 < m) (j : ℕ) :
    (∫ y in Ioi (0:ℝ), radialMomentIntegrand a b x m j y) =
      (a^m*x^(m/2))* ∑ i ∈ Finset.range (j+1),
        radialTransitionCoeff m b (a^2) i (j-i)*x^i := by
  have hA : (a*sqrt x/b)^2/(1/b) = a^2*x/b := by
    rw [div_pow,mul_pow,sq_sqrt hx.le];field_simp [hb.ne']
  calc
    _ = (exp (-(a^2*x)/b)/b*(a*sqrt x/b)^m) *
        ∫ y in Ioi (0:ℝ), ∑' n : ℕ, radialMonomialTerm m ((a*sqrt x/b)^2) (1/b) j n y := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact monomial_expand a b x m j ha hb hx hy
    _ = _ := by
      rw [radialBesselMonomial hm (sq_nonneg _) (by positivity) j,hA,one_div_one_div]
      simp only [←mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      simpa only [←mul_assoc] using finite_terms a b x m j i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ha hb hx

/-- The monomial moments of the radial Bessel kernel converge. -/
theorem radialMoment_integrable {a b x m : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hm : -1 < m) (j : ℕ) : IntegrableOn (radialMomentIntegrand a b x m j) (Ioi 0) := by
  by_contra h
  have hzero := integral_undef h
  rw [radialMoment_action ha hb hx hm] at hzero
  have term (i : ℕ) : 0≤radialTransitionCoeff m b (a^2) i (j-i) * x^i := by
    unfold radialTransitionCoeff
    have h₁ := (radialWeight_pos hm (i+(j-i))).le
    have h₂ := (radialWeight_pos hm i).le
    positivity
  have hp0 : 0<radialTransitionCoeff m b (a^2) 0 (j-0)*x^0 := by
    simp [radialTransitionCoeff]
    have hwj := radialWeight_pos hm j
    have hw0 := radialWeight_pos hm 0
    positivity
  have hpos := Finset.sum_pos' (fun i _ => term i) ⟨0,Finset.mem_range_succ_iff.mpr (Nat.zero_le j),hp0⟩
  exact (mul_pos (mul_pos (rpow_pos_of_pos ha m) (rpow_pos_of_pos hx _)) hpos).ne' hzero

/-- The value of a radial eigenpolynomial as a finite sum. -/
theorem eval_eigenpoly (m : ℝ) (j : ℕ) (x : ℝ) :
    (eigenpoly m j).eval x = ∑ i ∈ Finset.range (j+1), coefficient m j i*x^i := by
  simp [eigenpoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

/-- Interchange the two finite indices; no term with i>k is ever treated
as a nontruncated coefficient. -/
private theorem combine_triangular {m b c : ℝ} (hm : -1 < m) (hbc : b+c=1)
    (j : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (j+1), coefficient m j k *
       ∑ i ∈ Finset.range (k+1), radialTransitionCoeff m b c i (k-i)*x^i) =
      c^j*(eigenpoly m j).eval x := by
  classical
  let f := fun k i => if i≤k then coefficient m j k * radialTransitionCoeff m b c i (k-i)*x^i else 0
  have row (k : ℕ) (hk : k≤j) :
      coefficient m j k * (∑ i ∈ Finset.range (k+1), radialTransitionCoeff m b c i (k-i)*x^i) =
        ∑ i ∈ Finset.range (j+1), f k i := by
    rw [Finset.mul_sum]
    symm
    calc
      _ = ∑ i ∈ Finset.range (k+1), f k i :=
        (Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi =>
          if_neg (by simpa [Finset.mem_range] using hi : ¬i≤k))).symm
      _ = _ := Finset.sum_congr rfl (fun i hi => by simp [f,show i≤k by simpa using Finset.mem_range.mp hi,mul_assoc])
  have col (i : ℕ) (hi : i≤j) :
      (∑ k ∈ Finset.range (j+1), f k i)= c^j*coefficient m j i*x^i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show i+d+1=i+(d+1) by omega,Finset.sum_range_add]
    have H0 : (∑ k ∈ Finset.range i, f k i)=0 := by
      apply Finset.sum_eq_zero; intro k hk
      simp [f,not_le_of_gt (Finset.mem_range.mp hk)]
    rw [H0,zero_add,←radialTransition_eigen hm hbc i d,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    simp [f]
  calc
    _ = ∑ k ∈ Finset.range (j+1), ∑ i ∈ Finset.range (j+1), f k i :=
      Finset.sum_congr rfl (fun k hk => row k (by simpa using Finset.mem_range.mp hk))
    _ = ∑ i ∈ Finset.range (j+1), ∑ k ∈ Finset.range (j+1), f k i := Finset.sum_comm
    _ = _ := by
      simp_rw [eval_eigenpoly,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [col i (by simpa using Finset.mem_range.mp hi)];ring

/-- Radial physical transform of the complete eigenmode, including
the initial Gaussian and the half radial power. -/
theorem radialMode_action {a b x m : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x)
    (hm : -1 < m) (hbc : b+a^2=1) (j : ℕ) :
    (∫ y in Ioi (0:ℝ), (exp (-(a^2*x)/b)/b)*exp (-y/b) *
      regularCoefficient m (2*a*sqrt x*sqrt y/b) * radialPart m j y) =
      a^m*(a^2)^j * radialPart m j x := by
  let C := a^m*x^(m/2)
  have hsplit (y : ℝ) : (exp (-(a^2*x)/b)/b)*exp (-y/b) *
      regularCoefficient m (2*a*sqrt x*sqrt y/b) * radialPart m j y =
      ∑ k ∈ Finset.range (j+1), coefficient m j k * radialMomentIntegrand a b x m k y := by
    rw [radialPart,eval_eigenpoly]
    simp only [Finset.mul_sum,radialMomentIntegrand]
    apply Finset.sum_congr rfl;intro k _;ring
  simp_rw [hsplit]
  rw [integral_finsetSum _ (fun k _ => (radialMoment_integrable ha hb hx hm k).const_mul _)]
  simp_rw [integral_const_mul,radialMoment_action ha hb hx hm]
  calc
    _ = C*(∑ k ∈ Finset.range (j+1), coefficient m j k *
        ∑ i ∈ Finset.range (k+1), radialTransitionCoeff m b (a^2) i (k-i)*x^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _;dsimp [C];ring
    _ = _ := by rw [combine_triangular hm hbc];dsimp [C,radialPart];ring

end HearingTetrahedra.GermFormula.BlockAmplitude
