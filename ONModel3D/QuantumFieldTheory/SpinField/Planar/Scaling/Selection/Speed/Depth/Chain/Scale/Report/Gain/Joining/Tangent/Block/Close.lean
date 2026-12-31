module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reading
import Mathlib.Tactic.Linarith

/-! A first-moment neighborhood controls the squared discrepancy
of each bit. No symmetry of the reference is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field
open Sphere (Row remainder)

variable {A : Type} [Fintype A] {U P : Reader (A × Tag.Bits)}
    {μ : FieldLaw 2} {δ : ℝ} {j : Fin 2} {X Z : Row}

theorem close (hn : Near μ U δ P) (hx : Marks P j X) (hz : Marks U j Z) :
    Row.pair μ (remainder X Z 1) (remainder X Z 1) ≤ 4*δ := by
  have h : (∫ ω, Variation (signed P U) ω ∂μ.toMeasure) < δ := hn
  have h₀ : 0 ≤ ∫ ω, Variation (signed P U) ω ∂μ.toMeasure :=
    integral_nonneg fun ω => variation_nonneg (signed P U) ω
  refine (difference μ hx hz).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((discrepancy_integrable μ P U).const_mul (2:ℝ)) (.of_forall fun ω => ?_)).trans ?_
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (discrepancy _ _) (variation_nonneg _ _)
  rw [integral_const_mul]
  linarith only [h,h₀]

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
