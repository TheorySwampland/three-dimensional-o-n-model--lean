module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Orthogonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Run each scalar report at the precision prescribed for its site, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open Ramp.Budget.Plan.Fisher (input continuous_input)
open NonGaussian.Bridge.Prediction (coord)

variable {B H : ℝ} (Y : Panel)

theorem rate (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hx : 0 < X) (hy : Y.Fits U H)
    (he : ∀ j ∈ D, j.1 ∉ Y.support) {v : ℝ} (hv : 0 ≤ v)
    (i : ↥Y.support × Fin 2) :
    let W := Panel.mk Y.support (fun x => v * Y.weight x)
    let F := fun L => forecast β ν X U L (D ∪ W.read.toRight) A (NonGaussian.Bridge.Prediction.coord i.2 i.1.val)
    (∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law ν X A) ≤ B →
    (∫ p, Ramp.Shell.Fisher.more β ν X U J (P \ J) D A (Budget.Plan.Fisher.input X Y) 0 1 p v i ∂Magnetic.law ν X A) ≤ H/X*B := by
  intro W F hf
  have hl (i) : DependsOn (Budget.Plan.Fisher.input X Y i) (U : Set Site) := by
    intro σ τ h
    simp only [Budget.Plan.Fisher.input,Ramp.Channel.signal,h _ (hy.1 i.1.property)]
  have h := Ramp.Shell.Fisher.more_density X W hν hj (sdiff_subset.trans hp : P \ J ⊆ U) hd ha hy.1 he
    (Budget.Plan.Fisher.continuous_input X Y) hl 0 1 v (scaled_input Y hv X) i
  dsimp only at h
  rw [union_sdiff_self_eq_union] at h
  let a := Real.sqrt (Y.weight i.1.val / X)
  have hu (L) (p) :
      (∫ σ, Budget.Plan.Fisher.input X Y i σ ∂(Ramp.Budget.Trial.Magnetic.state β ν X U L (D ∪ W.read.toRight) A p).toMeasure) =
        a * F L p := integral_const_mul _ _
  rw [h]
  simp_rw [hu,← mul_sub,mul_pow]
  rw [integral_const_mul,show a^2 = Y.weight i.1.val/X from
    Real.sq_sqrt (div_nonneg (hy.2 _ i.1.property).1 hx.le)]
  exact mul_le_mul (div_le_div_of_nonneg_right (hy.2 _ i.1.property).2 hx.le) hf
    (integral_nonneg fun _ => sq_nonneg _) (div_nonneg ((hy.2 _ i.1.property).1.trans
      (hy.2 _ i.1.property).2) hx.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end
