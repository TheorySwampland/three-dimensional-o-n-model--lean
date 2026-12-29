module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The prediction loss at a cutoff scale decays with the scale.
Its Cesàro mean controls the total loss after summing the cutoff increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Filter
open Selection.Observation.Estimate
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

def factor (α : ℝ) (n : ℕ) : ℝ := Single.gain α 1 (max 1 ((n+1)/100))

theorem factor_nonneg (α : ℝ) (n : ℕ) : 0 ≤ factor α n := by
  unfold factor Single.gain
  positivity

theorem factor_zero {α : ℝ} (hα : 0 < α) : Tendsto (factor α) atTop (𝓝 0) := by
  apply (gain_zero hα 1).comp
  refine tendsto_atTop.2 fun k => (eventually_ge_atTop (100*k)).mono fun n hn => ?_
  exact (show k ≤ (n+1)/100 by omega).trans (le_max_right _ _)

theorem average_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun b : ℕ => (∑ n ∈ Finset.range b, factor α n) / b) atTop (𝓝 0) := by
  simpa only [div_eq_inv_mul] using (factor_zero hα).cesaro

theorem small_factor {α C D ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      C * (∑ n ∈ Finset.range (width m), factor α n) / width m +
        D * factor α (width m-1) ≤ ε := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width m by unfold width; omega) tendsto_id
  have hw' : Tendsto (fun m => width m-1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ width m-1 by unfold width; omega) tendsto_id
  have h := (((average_zero hα).comp hw).const_mul C).add
    (((factor_zero hα).comp hw').const_mul D)
  rw [mul_zero,mul_zero,add_zero] at h
  simpa only [Function.comp_apply,mul_div_assoc] using h.eventually_le_const hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
