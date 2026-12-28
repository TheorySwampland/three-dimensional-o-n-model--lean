module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mask

public import Mathlib.Probability.Kernel.CompProdEqIff

/-! The tower identity holds almost surely for the entire redraw
kernel. It can consequently be applied to a reading depending also
on the starting configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory ProbabilityTheory StatisticalMechanics.CenterPlane
open scoped ProbabilityTheory

variable {J K : Set Site} {X : Reading}

theorem predict_tower (hk : K ⊆ J) (hx : Valid X) :
    predictOld K (predictOld J X) =ᵐ[vacuum] predictOld K X := by
  have hm := observed_mono (N := 2) hk
  exact (predictOld_eq K (predictOld_valid J hx)).symm.trans
    ((condExp_congr_ae (predictOld_eq J hx).symm).trans
      ((condExp_condExp_of_le hm (observed_le _ _)).trans (predictOld_eq K hx)))

theorem redraw_tower (hk : K ⊆ J) : redraw J ∘ₖ redraw K =ᵐ[vacuum] redraw K := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,Measure.compProd_apply_prod hs ht]
  let X := t.indicator (1 : Reading)
  have hx : Valid X := (show Valid (1:Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask ht
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [predict_tower hk hx] with σ hσ
  have he : (∫ τ, X τ ∂(redraw J ∘ₖ redraw K) σ) = ∫ τ, X τ ∂redraw K σ :=
    (Kernel.integral_comp (a := σ) (κ := redraw K) (η := redraw J)
      (f := X) (hx.int _)).trans hσ
  rw [show X = t.indicator (1:Reading) from rfl,integral_indicator_one ht,
    integral_indicator_one ht,measureReal_def,measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem redraw_stationary (J : Set Site) : redraw J ∘ₘ vacuum = vacuum := by
  refine Measure.ext fun t ht => ?_
  let X := t.indicator (1 : Reading)
  have hx : Valid X := (show Valid (1:Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask ht
  have he : (∫ τ, X τ ∂redraw J ∘ₘ vacuum) = ∫ τ, X τ ∂vacuum :=
    (Kernel.integral_comp (a := ()) (κ := Kernel.const Unit vacuum) (η := redraw J)
      (f := X) (hx.int _)).trans
      ((integral_congr_ae (predictOld_eq J hx).symm).trans (integral_condExp (observed_le _ _)))
  rw [show X = t.indicator (1:Reading) from rfl,integral_indicator_one ht,
    integral_indicator_one ht,measureReal_def,measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
