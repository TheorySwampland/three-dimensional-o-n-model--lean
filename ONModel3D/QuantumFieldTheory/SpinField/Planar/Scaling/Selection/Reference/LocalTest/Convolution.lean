module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Constant
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! The formal test action respects noncommutative power series multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open MvPowerSeries Action Action.Series

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- Operator multiplication acts coefficientwise by convolution. -/
def operate (a : MvPowerSeries ι (Module.End ℝ E)) :=
  lift fun d => coeff d a

theorem operate_mul (a b : MvPowerSeries ι (Module.End ℝ E)) (x : Series ι E) :
    operate (a*b) x = operate a (operate b x) := by
  suffices h : operate (a*b) = (operate a).comp (operate b) from DFunLike.congr_fun h x
  refine Series.lift_ext fun e => ?_
  apply Series.ext
  intro d
  rw [LinearMap.comp_apply,operate,operate,operate,lift_embed,lift_term,coeff_mul,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [lift_embed,mul_apply_eq_comp]

theorem operate_one (x : Series ι E) :
    operate (1 : MvPowerSeries ι (Module.End ℝ E)) x = x := by
  suffices h : operate (1 : MvPowerSeries ι (Module.End ℝ E)) = LinearMap.id
    from DFunLike.congr_fun h x
  refine Series.lift_ext fun e => ?_
  apply Series.ext
  intro d
  rw [LinearMap.id_apply,operate,lift_embed,term_embed,coeff_one]
  split <;> rfl

theorem operate_C (L : Module.End ℝ E) (x : Series ι E) :
    operate (C L) x = linear L x := by
  suffices h : operate (C L : MvPowerSeries ι _) = linear L from DFunLike.congr_fun h x
  refine Series.lift_ext fun e => ?_
  apply Series.ext
  intro d
  rw [operate,lift_embed,linear_embed,term_embed,coeff_C]
  split <;> rfl

omit [Fintype ι] in
theorem operate_sub (a b : MvPowerSeries ι (Module.End ℝ E)) (x : Series ι E) :
    operate (a-b) x = operate a x - operate b x := by
  apply Series.ext
  intro d
  simp only [operate,lift_term,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
