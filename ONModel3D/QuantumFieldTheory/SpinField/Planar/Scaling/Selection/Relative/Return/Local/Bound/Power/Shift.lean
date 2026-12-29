module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Block

/-! Testing any finite translation difference preserves weighted moment control. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference
open Letter.Packet Letter.Packet.Field
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}

theorem controlled_pow (hL : Controlled L) (u : Site) (k : ℕ) :
    Controlled (L.comp ((shiftMap v.fixed v.homogeneous u - 1)^k)) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id] using hL
  | succ k ih =>
    rw [pow_succ]
    exact controlled (v := v) ih u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
