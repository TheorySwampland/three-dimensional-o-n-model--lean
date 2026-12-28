module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Unit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A moving axial separation reads the exact two-point power in the same thermal realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Critical.Drop (axial)
open Stress (position)
open Visible.Endpoint (centers steps steps_upper steps_limit steps_pos outerWidth)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {p : ℕ → ℕ+} {Δ t : ℝ}

theorem axial_limit (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) {r : ℝ} (hr : 0 < r) {l : ℕ → ℕ}
    (hl : Tendsto (fun i => (a i).val * (l i : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun i => (z i).val ^ 2 * axial (XY.freeState (b i)) (l i))
      atTop (𝓝 (r ^ (-2 * Δ))) := by
  let q : Point 2 := Pi.single 0 r
  let y : Config 2 2 := ![0, q]
  let x (i : ℕ) : Fin 2 → Site := ![0, Pi.single 0 (l i : ℤ)]
  have hq : (0 : Point 2) ≠ q := fun he => hr.ne (by simpa [q] using congrFun he 0)
  have hy : Function.Injective y := Matrix.injective_pair_iff_ne.mpr hq
  have hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · have he (t : Spacing) : position t 0 = 0 := by ext; simp [position]
      change Tendsto (fun i => position (a i) 0) atTop (𝓝 (0 : Point 2))
      simp only [he]
      exact tendsto_const_nhds
    exact Reheat.position_axis hl
  obtain ⟨_, _, _, _, _, _, hu⟩ := h.canonical hS hs
  have he : Reheat.componentKernel P 2 ![0,0] y = r ^ (-2 * Δ) := by
    refine ((hu 0 0 0 q hq).trans (ite_eq_left rfl)).trans ?_
    change Critical.Interaction.radius (0 - q) ^ (-2 * Δ) = _
    rw [zero_sub, Stress.Geometry.interaction_radius, Stress.Geometry.radius_neg,
      ← Stress.Geometry.interaction_radius]
    simp [q, Critical.Interaction.radius, Pi.single_apply, Real.sqrt_sq hr.le]
  have hl' := h.moving_component hS ![0,0] hy hx
  erw [he] at hl'
  refine hl'.congr fun i => ?_
  have hf := Length.input (b i)
  simp only [mul_pow, Real.sq_sqrt zero_le_two, spinMoment, Fin.prod_univ_two,
    x, Matrix.cons_val_zero, Matrix.cons_val_one, axial]
  erw [hf.symmetric.coordinate_pair hf.reflected.stationary 0 0 (Pi.single 0 (l i : ℤ))]
  norm_num only [sub_zero, show ((2 : ℕ+) : ℝ) = 2 by norm_num]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
