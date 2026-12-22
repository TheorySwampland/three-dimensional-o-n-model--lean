module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Offset

/-! Use the critical Gram action on point words. Adjoint compatibility ensures that every allowed translation descends to the null quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame} [f.NeBot] (h : Limit.Joint ν η f v)

def action (a : Offset P) : Module.End ℂ (gram h P).domain :=
  (gram h P).action (fun w => shift w a)

theorem action_ket (a : Offset P) (w : Side P) :
    action h a ((gram h P).ket w) = (gram h P).ket (shift w a) :=
  (gram h P).action_ket (q := fun u => shift u (adj a)) (fun w u => shift_entry h w u a) w

theorem action_adjoint (a : Offset P) (x y : (gram h P).domain) :
    ⟪action h a x,y⟫_ℂ = ⟪x,action h (adj a) y⟫_ℂ :=
  (gram h P).action_adjoint (fun w u => shift_entry h w u a) x y

theorem action_zero : action h (0 : Offset P) = 1 := by
  apply (gram h P).end_ext
  intro w
  rw [action_ket,shift_zero]
  rfl

theorem action_add (a b : Offset P) : action h (a+b) = action h a * action h b := by
  apply (gram h P).end_ext
  intro w
  rw [mul_apply_eq_comp,action_ket,action_ket,action_ket,shift_add]

theorem action_sq (a : Offset P) (x : (gram h P).domain) :
    ‖action h a x‖^2 = (⟪x,action h (adj a+a) x⟫_ℂ).re := by
  rw [action_add,mul_apply_eq_comp,← action_adjoint]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
