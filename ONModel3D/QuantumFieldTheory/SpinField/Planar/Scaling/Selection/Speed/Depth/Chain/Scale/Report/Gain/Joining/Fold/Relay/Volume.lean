module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Transfer
import Mathlib.Tactic.Ring

/-! Attach the physical volume before separating the lag factors in the finite expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]

def volume (B R : ℝ) (i : ℕ) := (R*B^i)^3

theorem volume_ratio (B R : ℝ) {i n : ℕ} (hi : i ≤ n) :
    volume B R n = B^(3*(n-i)) * volume B R i := by
  unfold volume
  rw [show B^n = B^(n-i) * B^i by rw [← pow_add,Nat.sub_add_cancel hi],
    Nat.mul_comm 3 (n-i),pow_mul]
  ring

namespace System

variable (S : System Ω κ)

def column (B R : ℝ) (X : Ω → Direction) (i : ℕ) (b : κ) :=
  C (volume B R i) * S.row i b X

def term (B : ℝ) (O : Ω → Direction) (i n : ℕ) (b : κ) :=
  C (B^(3*(n-i))) * S.bridge O i n b

theorem expansion (B R : ℝ) (O X : Ω → Direction) (n : ℕ) :
    C (volume B R n) * S.law.law (O * X) =
      C (volume B R n) * S.law.law (O * S.transfer 0 n X) +
      ∑ i ∈ range n, ∑ b, S.term B O i n b * S.column B R X i b := by
  change C _ * pairing S.law O X = C _ * pairing S.law O _ + _
  rw [expansion_raw,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,volume_ratio B R (mem_range.mp hi).le,map_mul]
  refine sum_congr rfl fun b _ => ?_
  unfold term column
  ring

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
