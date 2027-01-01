module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Divide

/-! The scalar removed from the numerator is always the one used to update the full denominator, including after deleting sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

theorem updated (h : Regular t a U) (f : Finset Site → E) (z : K) :
    z⁻¹ • evaluate t f U =
      (z / pressure t a U)⁻¹ • evaluate t (divide t a f) U := by
  rw [normalized h f,smul_smul,inv_div,div_eq_mul_inv,mul_comm z⁻¹]

theorem ratio (h : Regular t a U) (f : Finset Site → E) (g : Finset Site → K) :
    (evaluate t g U)⁻¹ • evaluate t f U =
      (evaluate t (divide t a g) U)⁻¹ • evaluate t (divide t a f) U := by
  rw [updated h f,normalized h g,smul_eq_mul,mul_div_cancel_left₀ _ (h _ Subset.rfl)]

theorem zero_value (h : a ∅ = 1) (f : Finset Site → E) (t : K) :
    divide t a f ∅ = f ∅ := by
  rw [recurrence]
  simp [pressure,h,ssubsets]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
