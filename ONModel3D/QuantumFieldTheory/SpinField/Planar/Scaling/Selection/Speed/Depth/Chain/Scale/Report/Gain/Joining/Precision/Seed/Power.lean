module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Ternary

/-! The long ratio is an odd integer and is commensurate with every
positive ternary observation width. No second scale choice is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Ladder (tri width_tri)

variable {κ : Type} {F : Frame κ} {w : ℕ}

namespace Bare.Rooted

theorem ratio_three (hp : F.period = (3:ℝ)^w) :
    F.ratio.val = ((3^(w*F.long) : ℕ) : ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,← hp]
  rfl

theorem ternary_ratio (hp : F.period = (3:ℝ)^w) (l : ℕ) :
    F.ratio.val^l = (width (tri l):ℝ)^(w*F.long) := by
  rw [ratio_three hp,width_tri,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm]

theorem odd_ratio (hp : F.period = (3:ℝ)^w) (hb : 1 < F.ratio.val) :
    1 < 3^(w*F.long) ∧ _root_.Odd ((3:ℕ)^(w*F.long)) := by
  constructor
  · rw [ratio_three hp] at hb
    exact_mod_cast hb
  exact (show _root_.Odd (3:ℕ) from ⟨1,rfl⟩).pow

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
