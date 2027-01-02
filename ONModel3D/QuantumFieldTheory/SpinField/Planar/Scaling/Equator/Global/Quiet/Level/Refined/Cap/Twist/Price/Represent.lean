module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Estimate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! An exact representative on all quarter pairs reads the
polarized homogeneous form on the full real exterior row.
The two bounded square preparations give this conversion directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Modular (Cyclic)
open Cap.Row (self)
open Cap.Local (response)
open scoped InnerProductSpace Topology
open Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω w : H} {F : H → ℝ}
    {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {Z : ℕ → self M}

theorem squares (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (Y : self M.commutant) :
    Gap.start u v (1 + Y.val) - Gap.start u v (1 - Y.val) =
      Row.opposite u v Y + Row.opposite u v Y + (Row.opposite u v Y + Row.opposite u v Y) := by
  have h₁ := add_mem (one_mem _) Y.property.1
  have h₂ := sub_mem (one_mem _) Y.property.1
  have he : Image.square h₁ - Image.square h₂ = Y + Y + (Y + Y) := by
    apply Subtype.ext
    change star (1 + Y.val) * (1 + Y.val) - star (1 - Y.val) * (1 - Y.val) =
      Y.val + Y.val + (Y.val + Y.val)
    rw [star_add,star_sub,star_one,Y.property.2,add_mul,one_mul,mul_add,mul_one,
      sub_mul,one_mul,mul_sub,mul_one]
    abel
  have h := congrArg (Row.opposite u v) he
  rw [map_sub,map_add,map_add] at h
  exact h

theorem represent (h : Signal.Represents u v ⊤ F w Z) :
    Actual u v (Echo.weight F) w := by
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨_,fun n => ⟨Z n,rfl⟩,h.converges⟩,fun Y => ?_⟩
  have he {A : H →L[ℂ] H} (ha : A ∈ M.commutant) :
      Echo.weight F (A Ω) = (⟪w,Gap.start u v A⟫_ℂ).re :=
    congrArg Complex.re (Echo.read h.reads (Gap.pairing u v ha) (Submodule.mem_top))
  have h₁ := he (add_mem (one_mem _) Y.property.1)
  have h₂ := he (sub_mem (one_mem _) Y.property.1)
  rw [_root_.add_apply,one_apply_eq_self] at h₁
  rw [_root_.sub_apply,one_apply_eq_self] at h₂
  rw [response,h₁,h₂,← Complex.sub_re,← inner_sub_right,squares]
  simp only [inner_add_right,Complex.add_re]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
