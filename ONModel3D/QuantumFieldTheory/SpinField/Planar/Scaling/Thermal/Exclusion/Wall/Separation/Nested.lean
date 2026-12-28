module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The discrepancy with a reading already supported on a thinner
angular set cannot increase when a larger conditional prediction
is restricted to that set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics.CenterPlane

variable {H D : Set Site} {X Y : Reading}

theorem nested_loss (hd : H ⊆ D) (hx : Valid X) (hy : Valid Y) (hs : DependsOn Y H) :
    loss vacuum (predictOld H X) Y ≤ loss vacuum (predictOld D X) Y := by
  have hm := observed_mono (N := 2) hd
  have ht : vacuum[predictOld D X | observed 2 H] =ᵐ[vacuum] predictOld H X :=
    (condExp_congr_ae (predictOld_eq D hx).symm).trans
      ((condExp_condExp_of_le hm (observed_le _ _)).trans (predictOld_eq H hx))
  have he := condExp_sub ((predictOld_valid D hx).int vacuum) (hy.int vacuum) (observed 2 H)
  rw [condExp_of_stronglyMeasurable (observed_le _ _)
    (measurable_observed hy.1 hs).stronglyMeasurable (hy.int vacuum)] at he
  have hu := he.trans (ht.sub (Filter.EventuallyEq.refl _ _))
  refine le_trans ?_ (integral_abs_condExp_le (m := observed 2 H) (μ := vacuum) (predictOld D X - Y))
  exact (integral_congr_ae (hu.symm.fun_comp abs)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
