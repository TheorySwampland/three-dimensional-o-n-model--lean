module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Entry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Treat the magnetic dimension as one analytic entry. The actual positive scale is raised to that entry, and each complex point is controlled by the real part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

def power (y : ℝ) (f : Curve r) : Curve r := by
  refine ⟨fun z => Complex.exp (Real.log y * point z f),
    fun z hz => ?_,fun x => ?_,fun z hz => ?_⟩
  · exact ((analyticAt_const (v := (Real.log y:ℂ))).mul (regular f z hz)).cexp'
  · dsimp only
    rw [real_value,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_im]
  exact congrArg (fun w => Complex.exp (Real.log y*w)) (f.property.2.2 z hz)

theorem point_power (y : ℝ) (f : Curve r) (z : ℂ) :
    point z (power y f) = Complex.exp (Real.log y * point z f) := rfl

theorem read_power (hy : 0 < x) (f : Curve r) (t : ℝ) :
    read t (power x f) = x^(read t f) := by
  apply Complex.ofReal_injective
  rw [← real_value,point_power,real_value,Real.rpow_def_of_pos hy,Complex.ofReal_exp,Complex.ofReal_mul]

theorem norm_power (hy : 0 < x) (f : Curve r) (z : ℂ) :
    ‖point z (power x f)‖ = x^((point z f).re) := by
  rw [point_power,Complex.norm_exp,Complex.re_ofReal_mul,Real.rpow_def_of_pos hy]

theorem norm_power_le {y b : ℝ} (h₀ : 1 ≤ x) (hx : x ≤ y) (hb : 0 ≤ b)
    (f : Curve r) (hz : (point z f).re ≤ b) :
    ‖point z (power x f)‖ ≤ y^b := by
  rw [norm_power (zero_lt_one.trans_le h₀)]
  exact (Real.rpow_le_rpow_of_exponent_le h₀ hz).trans
    (Real.rpow_le_rpow (zero_le_one.trans h₀) hx hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
