import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

/-!
# Polynomial positivity for the singleton–partition comparison

These are the seven coefficients in the auxiliary variable `h`, after `k = 1 + 3u/4` and
`delta = w/5`.  Each is written as its positive minimum plus a sum of Bernstein monomials with
nonnegative rational coefficients.  The proofs use ring identities and positivity on the closed
unit square; no finite decision computation is involved.
-/

namespace HearingTetrahedra.HeatPairs

/-- The seven coefficients of the transformed comparison numerator. -/
def pairCoefficient (j : Fin 7) (k d : ℝ) : ℝ :=
  match j with
  | 0 => (5/8) * k^0 * d^0
      + (-1/2) * k^0 * d^1
      + (-7/8) * k^0 * d^2
      + (-1/2) * k^0 * d^3
      + (-9/64) * k^0 * d^4
      + (-1/64) * k^0 * d^5
      + (9/8) * k^1 * d^0
      + (-3/2) * k^1 * d^1
      + (-27/16) * k^1 * d^2
      + (-21/32) * k^1 * d^3
      + (-3/32) * k^1 * d^4
      + (5/8) * k^2 * d^0
      + (-13/8) * k^2 * d^1
      + (-9/8) * k^2 * d^2
      + (-7/32) * k^2 * d^3
      + (1/8) * k^3 * d^0
      + (-3/4) * k^3 * d^1
      + (-1/4) * k^3 * d^2
      + (-1/8) * k^4 * d^1
  | 1 => 4 * k^0 * d^0
      + (-19/8) * k^0 * d^1
      + (-49/16) * k^0 * d^2
      + (-17/16) * k^0 * d^3
      + (-3/16) * k^0 * d^4
      + (-1/64) * k^0 * d^5
      + (13/2) * k^1 * d^0
      + (-47/8) * k^1 * d^1
      + (-35/8) * k^1 * d^2
      + -1 * k^1 * d^3
      + (-3/32) * k^1 * d^4
      + 3 * k^2 * d^0
      + (-41/8) * k^2 * d^1
      + (-35/16) * k^2 * d^2
      + (-1/4) * k^2 * d^3
      + (1/2) * k^3 * d^0
      + (-15/8) * k^3 * d^1
      + (-3/8) * k^3 * d^2
      + (-1/4) * k^4 * d^1
  | 2 => (21/2) * k^0 * d^0
      + (-27/8) * k^0 * d^1
      + (-17/4) * k^0 * d^2
      + (-7/8) * k^0 * d^3
      + (-3/64) * k^0 * d^4
      + (31/2) * k^1 * d^0
      + -8 * k^1 * d^1
      + (-35/8) * k^1 * d^2
      + (-13/32) * k^1 * d^3
      + (23/4) * k^2 * d^0
      + (-23/4) * k^2 * d^1
      + (-11/8) * k^2 * d^2
      + (-1/32) * k^2 * d^3
      + (3/4) * k^3 * d^0
      + (-3/2) * k^3 * d^1
      + (-1/8) * k^3 * d^2
      + (-1/8) * k^4 * d^1
  | 3 => (29/2) * k^0 * d^0
      + (-7/8) * k^0 * d^1
      + (-43/16) * k^0 * d^2
      + (-3/8) * k^0 * d^3
      + (39/2) * k^1 * d^0
      + (-33/8) * k^1 * d^1
      + -2 * k^1 * d^2
      + (-1/16) * k^1 * d^3
      + (11/2) * k^2 * d^0
      + (-21/8) * k^2 * d^1
      + (-5/16) * k^2 * d^2
      + (1/2) * k^3 * d^0
      + (-3/8) * k^3 * d^1
  | 4 => (89/8) * k^0 * d^0
      + (13/8) * k^0 * d^1
      + (-5/8) * k^0 * d^2
      + (-1/16) * k^0 * d^3
      + (109/8) * k^1 * d^0
      + (-1/4) * k^1 * d^1
      + (-5/16) * k^1 * d^2
      + (21/8) * k^2 * d^0
      + (-3/8) * k^2 * d^1
      + (1/8) * k^3 * d^0
  | 5 => (9/2) * k^0 * d^0
      + (5/4) * k^0 * d^1
      + 5 * k^1 * d^0
      + (1/4) * k^1 * d^1
      + (1/2) * k^2 * d^0
  | 6 => (3/4) * k^0 * d^0
      + (1/4) * k^0 * d^1
      + (3/4) * k^1 * d^0

/-- The affine unit-square chart of a transformed numerator coefficient. -/
def affineCoefficient (j : Fin 7) (u w : ℝ) : ℝ :=
  pairCoefficient j (1 + 3 * u / 4) (w / 5)

/-- The seven-term coefficient sum in the auxiliary variable `h`. -/
def coefficientSum (k d h : ℝ) : ℝ :=
  pairCoefficient 0 k d + pairCoefficient 1 k d * h +
    pairCoefficient 2 k d * h^2 + pairCoefficient 3 k d * h^3 +
    pairCoefficient 4 k d * h^4 + pairCoefficient 5 k d * h^5 +
    pairCoefficient 6 k d * h^6

/-- The affine chart of the full coefficient sum. -/
def affineCoefficientSum (u w h : ℝ) : ℝ :=
  coefficientSum (1 + 3 * u / 4) (w / 5) h

/-- The product polynomial for the singleton cosines, including one zero node. -/
def singletonProduct (k v t : ℝ) : ℝ :=
  t^4 + k * t^3 + ((k^2 - 1) / 2) * t^2 + v * t

/-- The product polynomial for the four partition cosines. -/
def pairProduct (k d v t : ℝ) : ℝ :=
  t^4 + (k + d) * t^3 + ((k^2 - 1) / 2 + k * d + d^2 / 2) * t^2 +
    (k + d) * v * t + v^2

/-- The ordinary derivative of the singleton product in its transform variable. -/
def singletonProductDeriv (k v t : ℝ) : ℝ :=
  v + (k^2 - 1) * t + 3 * k * t^2 + 4 * t^3

/-- The ordinary derivative of the partition product in its transform variable. -/
def pairProductDeriv (k d v t : ℝ) : ℝ :=
  (k + d) * v + (k^2 - 1 + 2 * k * d + d^2) * t +
    3 * (k + d) * t^2 + 4 * t^3

/-- The exact comparison numerator before division by the positive square of `d`. -/
def rawComparisonNumerator (k d v t : ℝ) : ℝ :=
  let X := singletonProduct k v t
  let Y := pairProduct k d v t
  t^2 * (singletonProductDeriv k v t * Y - pairProductDeriv k d v t * X) -
    d * X * Y

/-- The comparison numerator after `v = d(2+2k+d)/4` and `t = 1+h`. -/
def comparisonNumerator (k d h : ℝ) : ℝ :=
  rawComparisonNumerator k d (d * (2 + 2 * k + d) / 4) (1 + h)

/-- The coefficient of `h^0` is strictly positive on the closed unit square. -/
theorem affineCoefficient_0_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 0 u w := by
  have h : affineCoefficient 0 u w = (17889/12500)
      + (13361/12500) * (u^0 * (1-u)^4 * w^0 * (1-w)^5)
      + (11111/2500) * (u^0 * (1-u)^4 * w^1 * (1-w)^4)
      + (69313/10000) * (u^0 * (1-u)^4 * w^2 * (1-w)^3)
      + (48053/10000) * (u^0 * (1-u)^4 * w^3 * (1-w)^2)
      + (49981/40000) * (u^0 * (1-u)^4 * w^4 * (1-w)^1)
      + (316901/50000) * (u^1 * (1-u)^3 * w^0 * (1-w)^5)
      + (269651/10000) * (u^1 * (1-u)^3 * w^1 * (1-w)^4)
      + (1748383/40000) * (u^1 * (1-u)^3 * w^2 * (1-w)^3)
      + (2613421/80000) * (u^1 * (1-u)^3 * w^3 * (1-w)^2)
      + (830039/80000) * (u^1 * (1-u)^3 * w^4 * (1-w)^1)
      + (3951/5000) * (u^1 * (1-u)^3 * w^5 * (1-w)^0)
      + (164541/12500) * (u^2 * (1-u)^2 * w^0 * (1-w)^5)
      + (4521687/80000) * (u^2 * (1-u)^2 * w^1 * (1-w)^4)
      + (7443399/80000) * (u^2 * (1-u)^2 * w^2 * (1-w)^3)
      + (22895061/320000) * (u^2 * (1-u)^2 * w^3 * (1-w)^2)
      + (31017/1280) * (u^2 * (1-u)^2 * w^4 * (1-w)^1)
      + (758277/320000) * (u^2 * (1-u)^2 * w^5 * (1-w)^0)
      + (18625207/1600000) * (u^3 * (1-u)^1 * w^0 * (1-w)^5)
      + (16026457/320000) * (u^3 * (1-u)^1 * w^1 * (1-w)^4)
      + (827827/10000) * (u^3 * (1-u)^1 * w^2 * (1-w)^3)
      + (10271027/160000) * (u^3 * (1-u)^1 * w^3 * (1-w)^2)
      + (7092749/320000) * (u^3 * (1-u)^1 * w^4 * (1-w)^1)
      + (739737/320000) * (u^3 * (1-u)^1 * w^5 * (1-w)^0)
      + (5994583/1600000) * (u^4 * (1-u)^0 * w^0 * (1-w)^5)
      + (20575207/1280000) * (u^4 * (1-u)^0 * w^1 * (1-w)^4)
      + (8475791/320000) * (u^4 * (1-u)^0 * w^2 * (1-w)^3)
      + (13095587/640000) * (u^4 * (1-u)^0 * w^3 * (1-w)^2)
      + (1124341/160000) * (u^4 * (1-u)^0 * w^4 * (1-w)^1)
      + (927171/1280000) * (u^4 * (1-u)^0 * w^5 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^1` is strictly positive on the closed unit square. -/
theorem affineCoefficient_1_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 1 u w := by
  have h : affineCoefficient 1 u w = (2096209/200000)
      + (703791/200000) * (u^0 * (1-u)^4 * w^0 * (1-w)^5)
      + (579791/40000) * (u^0 * (1-u)^4 * w^1 * (1-w)^4)
      + (447791/20000) * (u^0 * (1-u)^4 * w^2 * (1-w)^3)
      + (307421/20000) * (u^0 * (1-u)^4 * w^3 * (1-w)^2)
      + (158293/40000) * (u^0 * (1-u)^4 * w^4 * (1-w)^1)
      + (1228791/50000) * (u^1 * (1-u)^3 * w^0 * (1-w)^5)
      + (535333/5000) * (u^1 * (1-u)^3 * w^1 * (1-w)^4)
      + (3612239/20000) * (u^1 * (1-u)^3 * w^2 * (1-w)^3)
      + (2902229/20000) * (u^1 * (1-u)^3 * w^3 * (1-w)^2)
      + (860359/16000) * (u^1 * (1-u)^3 * w^4 * (1-w)^1)
      + (542571/80000) * (u^1 * (1-u)^3 * w^5 * (1-w)^0)
      + (2757249/50000) * (u^2 * (1-u)^2 * w^0 * (1-w)^5)
      + (9820371/40000) * (u^2 * (1-u)^2 * w^1 * (1-w)^4)
      + (68355843/160000) * (u^2 * (1-u)^2 * w^2 * (1-w)^3)
      + (57588333/160000) * (u^2 * (1-u)^2 * w^3 * (1-w)^2)
      + (23118603/160000) * (u^2 * (1-u)^2 * w^4 * (1-w)^1)
      + (3427821/160000) * (u^2 * (1-u)^2 * w^5 * (1-w)^0)
      + (20339703/400000) * (u^3 * (1-u)^1 * w^0 * (1-w)^5)
      + (73155187/320000) * (u^3 * (1-u)^1 * w^1 * (1-w)^4)
      + (129056999/320000) * (u^3 * (1-u)^1 * w^2 * (1-w)^3)
      + (110924459/320000) * (u^3 * (1-u)^1 * w^3 * (1-w)^2)
      + (45939173/320000) * (u^3 * (1-u)^1 * w^4 * (1-w)^1)
      + (3594141/160000) * (u^3 * (1-u)^1 * w^5 * (1-w)^0)
      + (6704457/400000) * (u^4 * (1-u)^0 * w^0 * (1-w)^5)
      + (48420281/640000) * (u^4 * (1-u)^0 * w^1 * (1-w)^4)
      + (42956231/320000) * (u^4 * (1-u)^0 * w^2 * (1-w)^3)
      + (18617173/160000) * (u^4 * (1-u)^0 * w^3 * (1-w)^2)
      + (15622553/320000) * (u^4 * (1-u)^0 * w^4 * (1-w)^1)
      + (4995723/640000) * (u^4 * (1-u)^0 * w^5 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^2` is strictly positive on the closed unit square. -/
theorem affineCoefficient_2_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 2 u w := by
  have h : affineCoefficient 2 u w = (1133377/40000)
      + (166623/40000) * (u^0 * (1-u)^4 * w^0 * (1-w)^4)
      + (129123/10000) * (u^0 * (1-u)^4 * w^1 * (1-w)^3)
      + (266769/20000) * (u^0 * (1-u)^4 * w^2 * (1-w)^2)
      + (22959/5000) * (u^0 * (1-u)^4 * w^3 * (1-w)^1)
      + (192999/5000) * (u^1 * (1-u)^3 * w^0 * (1-w)^4)
      + (678621/5000) * (u^1 * (1-u)^3 * w^1 * (1-w)^3)
      + (217161/1250) * (u^1 * (1-u)^3 * w^2 * (1-w)^2)
      + (7571151/80000) * (u^1 * (1-u)^3 * w^3 * (1-w)^1)
      + (57711/3200) * (u^1 * (1-u)^3 * w^4 * (1-w)^0)
      + (1906119/20000) * (u^2 * (1-u)^2 * w^0 * (1-w)^4)
      + (3464613/10000) * (u^2 * (1-u)^2 * w^1 * (1-w)^3)
      + (18576153/40000) * (u^2 * (1-u)^2 * w^2 * (1-w)^2)
      + (86584311/320000) * (u^2 * (1-u)^2 * w^3 * (1-w)^1)
      + (3668931/64000) * (u^2 * (1-u)^2 * w^4 * (1-w)^0)
      + (14686593/160000) * (u^3 * (1-u)^1 * w^0 * (1-w)^4)
      + (13539843/40000) * (u^3 * (1-u)^1 * w^1 * (1-w)^3)
      + (147956841/320000) * (u^3 * (1-u)^1 * w^2 * (1-w)^2)
      + (22108491/80000) * (u^3 * (1-u)^1 * w^3 * (1-w)^1)
      + (3884517/64000) * (u^3 * (1-u)^1 * w^4 * (1-w)^0)
      + (4947117/160000) * (u^4 * (1-u)^0 * w^0 * (1-w)^4)
      + (146993619/1280000) * (u^4 * (1-u)^0 * w^1 * (1-w)^3)
      + (202659741/1280000) * (u^4 * (1-u)^0 * w^2 * (1-w)^2)
      + (122629149/1280000) * (u^4 * (1-u)^0 * w^3 * (1-w)^1)
      + (5477199/256000) * (u^4 * (1-u)^0 * w^4 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^3` is strictly positive on the closed unit square. -/
theorem affineCoefficient_3_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 3 u w := by
  have h : affineCoefficient 3 u w = (76393/2000)
      + (3607/2000) * (u^0 * (1-u)^3 * w^0 * (1-w)^3)
      + (7621/2000) * (u^0 * (1-u)^3 * w^1 * (1-w)^2)
      + (4021/2000) * (u^0 * (1-u)^3 * w^2 * (1-w)^1)
      + (58821/2000) * (u^1 * (1-u)^2 * w^0 * (1-w)^3)
      + (163713/2000) * (u^1 * (1-u)^2 * w^1 * (1-w)^2)
      + (299211/4000) * (u^1 * (1-u)^2 * w^2 * (1-w)^1)
      + (178767/8000) * (u^1 * (1-u)^2 * w^3 * (1-w)^0)
      + (14337/250) * (u^2 * (1-u)^1 * w^0 * (1-w)^3)
      + (1309377/8000) * (u^2 * (1-u)^1 * w^1 * (1-w)^2)
      + (4945143/32000) * (u^2 * (1-u)^1 * w^2 * (1-w)^1)
      + (1542411/32000) * (u^2 * (1-u)^1 * w^3 * (1-w)^0)
      + (479231/16000) * (u^3 * (1-u)^0 * w^0 * (1-w)^3)
      + (5518547/64000) * (u^3 * (1-u)^0 * w^1 * (1-w)^2)
      + (82313/1000) * (u^3 * (1-u)^0 * w^2 * (1-w)^1)
      + (1666161/64000) * (u^3 * (1-u)^0 * w^3 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^4` is strictly positive on the closed unit square. -/
theorem affineCoefficient_4_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 4 u w := by
  have h : affineCoefficient 4 u w = (55/2)
      + (1/5) * (u^0 * (1-u)^3 * w^1 * (1-w)^2)
      + (29/80) * (u^0 * (1-u)^3 * w^2 * (1-w)^1)
      + (81/500) * (u^0 * (1-u)^3 * w^3 * (1-w)^0)
      + (231/16) * (u^1 * (1-u)^2 * w^0 * (1-w)^3)
      + (3501/80) * (u^1 * (1-u)^2 * w^1 * (1-w)^2)
      + (14109/320) * (u^1 * (1-u)^2 * w^2 * (1-w)^1)
      + (118113/8000) * (u^1 * (1-u)^2 * w^3 * (1-w)^0)
      + (489/16) * (u^2 * (1-u)^1 * w^0 * (1-w)^3)
      + (11769/128) * (u^2 * (1-u)^1 * w^1 * (1-w)^2)
      + (29463/320) * (u^2 * (1-u)^1 * w^2 * (1-w)^1)
      + (491001/16000) * (u^2 * (1-u)^1 * w^3 * (1-w)^0)
      + (8283/512) * (u^3 * (1-u)^0 * w^0 * (1-w)^3)
      + (24853/512) * (u^3 * (1-u)^0 * w^1 * (1-w)^2)
      + (24833/512) * (u^3 * (1-u)^0 * w^2 * (1-w)^1)
      + (1032843/64000) * (u^3 * (1-u)^0 * w^3 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^5` is strictly positive on the closed unit square. -/
theorem affineCoefficient_5_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 5 u w := by
  have h : affineCoefficient 5 u w = 10
      + (3/10) * (u^0 * (1-u)^2 * w^1 * (1-w)^0)
      + (9/2) * (u^1 * (1-u)^1 * w^0 * (1-w)^1)
      + (411/80) * (u^1 * (1-u)^1 * w^1 * (1-w)^0)
      + (153/32) * (u^2 * (1-u)^0 * w^0 * (1-w)^1)
      + (819/160) * (u^2 * (1-u)^0 * w^1 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The coefficient of `h^6` is strictly positive on the closed unit square. -/
theorem affineCoefficient_6_pos {u w : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < affineCoefficient 6 u w := by
  have h : affineCoefficient 6 u w = (3/2)
      + (1/20) * (u^0 * (1-u)^1 * w^1 * (1-w)^0)
      + (9/16) * (u^1 * (1-u)^0 * w^0 * (1-w)^1)
      + (49/80) * (u^1 * (1-u)^0 * w^1 * (1-w)^0)
    := by
    unfold affineCoefficient pairCoefficient
    ring
  rw [h]
  positivity

/-- The transformed numerator is exactly the square of `d` times the seven
coefficient polynomials. -/
theorem comparisonNumerator_expand (k d h : ℝ) :
    comparisonNumerator k d h = d^2 * coefficientSum k d h := by
  unfold comparisonNumerator rawComparisonNumerator singletonProduct pairProduct
    singletonProductDeriv pairProductDeriv coefficientSum pairCoefficient
  ring

/-- The full coefficient sum is positive on the closed unit square for every
nonnegative auxiliary variable. -/
theorem affineCoefficientSum_pos {u w h : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hh : 0 ≤ h) :
    0 < affineCoefficientSum u w h := by
  have h₀ := affineCoefficient_0_pos hu₀ hu₁ hw₀ hw₁
  have h₁ := affineCoefficient_1_pos hu₀ hu₁ hw₀ hw₁
  have h₂ := affineCoefficient_2_pos hu₀ hu₁ hw₀ hw₁
  have h₃ := affineCoefficient_3_pos hu₀ hu₁ hw₀ hw₁
  have h₄ := affineCoefficient_4_pos hu₀ hu₁ hw₀ hw₁
  have h₅ := affineCoefficient_5_pos hu₀ hu₁ hw₀ hw₁
  have h₆ := affineCoefficient_6_pos hu₀ hu₁ hw₀ hw₁
  have g₁ : 0 ≤ affineCoefficient 1 u w * h := mul_nonneg h₁.le hh
  have g₂ : 0 ≤ affineCoefficient 2 u w * h^2 := mul_nonneg h₂.le (pow_nonneg hh _)
  have g₃ : 0 ≤ affineCoefficient 3 u w * h^3 := mul_nonneg h₃.le (pow_nonneg hh _)
  have g₄ : 0 ≤ affineCoefficient 4 u w * h^4 := mul_nonneg h₄.le (pow_nonneg hh _)
  have g₅ : 0 ≤ affineCoefficient 5 u w * h^5 := mul_nonneg h₅.le (pow_nonneg hh _)
  have g₆ : 0 ≤ affineCoefficient 6 u w * h^6 := mul_nonneg h₆.le (pow_nonneg hh _)
  unfold affineCoefficientSum coefficientSum
  unfold affineCoefficient at h₀ h₁ h₂ h₃ h₄ h₅ h₆ g₁ g₂ g₃ g₄ g₅ g₆
  nlinarith

/-- The exact transformed comparison numerator is strictly positive whenever
`d` is positive. -/
theorem affineComparisonNumerator_pos {u w h : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hw₁ : w ≤ 1) (hd : 0 < w / 5) (hh : 0 ≤ h) :
    0 < comparisonNumerator (1 + 3 * u / 4) (w / 5) h := by
  rw [comparisonNumerator_expand]
  have hw₀ : 0 ≤ w := by linarith
  have hs := affineCoefficientSum_pos hu₀ hu₁ hw₀ hw₁ hh
  unfold affineCoefficientSum at hs
  exact mul_pos (sq_pos_of_pos hd) hs

/-- The raw comparison numerator is positive throughout the physical parameter
box, without exposing the affine Bernstein chart in its statement. -/
theorem rawComparisonNumerator_pos {k d v t : ℝ}
    (hk₀ : 1 < k) (hk₁ : k < 7 / 4) (hd₀ : 0 < d) (hd₁ : d < 1 / 5)
    (hv : v = d * (2 + 2 * k + d) / 4) (ht : 1 ≤ t) :
    0 < rawComparisonNumerator k d v t := by
  subst v
  let u := 4 * (k - 1) / 3
  let w := 5 * d
  let h := t - 1
  have hu₀ : 0 ≤ u := by dsimp [u]; linarith
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith
  have hw₁ : w ≤ 1 := by dsimp [w]; linarith
  have hdw : 0 < w / 5 := by dsimp [w]; positivity
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hu : 1 + 3 * u / 4 = k := by dsimp [u]; ring
  have hw : w / 5 = d := by dsimp [w]; ring
  have ht' : 1 + h = t := by dsimp [h]; ring
  rw [← hu, ← hw, ← ht']
  exact affineComparisonNumerator_pos hu₀ hu₁ hw₁ hdw hh

end HearingTetrahedra.HeatPairs
