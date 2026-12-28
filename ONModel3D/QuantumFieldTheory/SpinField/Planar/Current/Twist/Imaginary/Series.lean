module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Definition

/-! An oriented exponential weight on the currents of an ordinary XY
bridge. It leaves both charge conservation and the holding exponents
unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics PhaseDiagram XY XY.Current
open FixedCenter.Five.Angular (bias)
open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype E]

def factor (b : E → ℝ) (m : Arrow E → ℕ) : ℝ :=
  ratePower (fun d => Real.exp (bias b d)) m

theorem factor_pos (b : E → ℝ) (m : Arrow E → ℕ) : 0 < factor b m :=
  Finset.prod_pos fun _ _ => pow_pos (Real.exp_pos _) _

theorem factor_succ [DecidableEq E] (b : E → ℝ) (m : Arrow E → ℕ) (d : Arrow E) :
    factor b (m + Pi.single d 1) = factor b m * Real.exp (bias b d) := by
  rw [factor,ratePower_add,ratePower_single]
  rfl

theorem weight_shift (A b : E → ℝ) (m : Arrow E → ℕ) :
    XY.Current.weight (FixedCenter.Five.Angular.rate A b) m =
      factor b m * XY.Current.weight (rate A) m := by
  rw [XY.Current.weight,XY.Current.weight,factor,ratePower,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [FixedCenter.Five.Angular.rate,rate,mul_pow]
  ring

theorem sector_shift (q : E → XY.Charge I) (A b : E → ℝ) (p : XY.Charge I)
    (m : Arrow E → ℕ) :
    sector (direction q) (FixedCenter.Five.Angular.rate A b) p m =
      factor b m * sector (direction q) (rate A) p m := by
  simp only [sector, weight_shift, mul_ite, mul_zero]

variable [Fintype I]

def total (q : E → XY.Charge I) (A b : E → ℝ) (p : XY.Charge I) : ℝ :=
  insertion p (generating (direction q) (FixedCenter.Five.Angular.rate A b))

theorem total_zero (q : E → XY.Charge I) (A : E → ℝ) (p : XY.Charge I) :
    total q A 0 p = coefficient q A p := by
  have he : FixedCenter.Five.Angular.rate A 0 = rate A := by
    funext d
    simp [FixedCenter.Five.Angular.rate,FixedCenter.Five.Angular.bias,rate]
  rw [total,he,insertion_generating]

variable (g : NonGaussian.Bridge.Graph I E) (b : E → ℝ)

def displaced (q : I → ℝ) (x y : I) : ℝ :=
  Real.sqrt (q x) * Real.sqrt (q y) *
    total g.charge (g.weaken q) b (evaluation x / evaluation y)

theorem continuous_displaced (x y : I) : Continuous fun q => displaced g b q x y := by
  apply ((continuous_apply x).sqrt.mul (continuous_apply y).sqrt).mul
  simp only [total,generating]
  refine (insertion _).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  exact continuous_finsetSum _ fun d _ =>
    (((g.continuous_weaken d.1).div_const 2).mul continuous_const).smul continuous_const

variable [DecidableEq I]

theorem displaced_series {q : I → ℝ} (hq : 0 ≤ q) (x y : I) :
    HasSum (fun m => factor b m * term g q (Pi.single x 1) (Pi.single y 1) m)
      (displaced g b q x y) := by
  refine ((hasSum_sector (direction g.charge) (FixedCenter.Five.Angular.rate (g.weaken q) b)
    (evaluation x / evaluation y)).mul_left (Real.sqrt (q x) * Real.sqrt (q y))).congr_fun ?_
  intro m
  rw [sector_shift, Sector.term_eq g hq]
  simp only [ratePower_single,Function.comp_apply,monomial_single,pow_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
