module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Diagonal

/-! On a single shell the nonnegative four-spin reading absorbs the
uniform bound on the eight-spin factor. For two separated windows
it suffices to average the bounds on the full Gram entry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Scaling.Collision NonGaussian
open Gram (f b)
open Estimate (Pair)

variable {ν : State} {k : ℕ} {P Q : Pair} {W V : Plan} {E D : Set Pair}

theorem form_le (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (hw : W.Inside k E) {c : ℝ} (he : ∀ T ∈ E, ∀ U ∈ E, b (Gram.read ν z k) P Q T U ≤ c) :
    form ν z k P Q W W ≤ c * energy ν z k W := by
  have hm := avg_map k W W (f (Gram.read ν z k)) c 0
  simp only [add_zero] at hm
  unfold form energy
  rw [← hm]
  refine avg_le hw hw fun T hT U hU => ?_
  rw [Gram.entry, mul_comm c]
  exact mul_le_mul_of_nonneg_left (he T hT U hU) (Gram.read_nonneg hν z k _ _)

theorem form_between (ν : State) (z : UnitFn) (hw : W.Inside k E) (hv : V.Inside k D)
    {l r : ℝ} (he : ∀ T ∈ E, ∀ U ∈ D, l < Gram.entry (Gram.read ν z k) P Q T U ∧
      Gram.entry (Gram.read ν z k) P Q T U < r) :
    l ≤ form ν z k P Q W V ∧ form ν z k P Q W V ≤ r :=
  avg_between hw hv he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
