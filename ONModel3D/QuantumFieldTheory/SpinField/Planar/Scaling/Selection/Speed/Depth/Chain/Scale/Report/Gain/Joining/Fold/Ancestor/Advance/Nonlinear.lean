module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Degree

/-! Recover the full positive-order update from the previously constructed source and its last linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Reference
open Recovery.Letter (Word)
open Update.Power (Pair)
open Reverse (Test)
open Marginal

variable {A : Type} [Fintype A] {s d n : ℕ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Update.Power (update extract update_form)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Jet (point layers source term)
open Marginal.Field (linear_last omit_last)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (Y : Jet.Field q) (F : Jet.Law A s) (j : ℕ)

local notation "p₀" => positive (hq j) hκ
local notation "p₁" => positive (hq (j+1)) hκ
local notation "u" => point hκ hq Y F j

theorem nonlinear (n : ℕ) :
    (∑ d ∈ range (n+1), extract ((n+1)^2) (n+1)
      (fun t => update hc p₀ p₁ s d (Jet.curve u (n+1) t))) =
    update hc p₀ p₁ s 0 (u n) + source hc hκ hq Y F n j := by
  rw [sum_range_succ',add_comm,Jet.source]
  unfold Jet.curve
  rw [linear_last (update_form hc p₀ p₁ s 0)]
  refine congrArg (_ + ·) (sum_congr rfl fun d hd => ?_)
  exact omit_last (update_form hc p₀ p₁ s (d+1)) (by omega)
    (Nat.succ_le_succ (mem_range.mp hd)) u

theorem linear (ht : K.push (q j) = q (j+1)) (n : ℕ) :
    (update hc p₀ p₁ s 0 (u n)).2 =
      (F n (j+1)).comp (Reverse.predict hc hκ hq s j) +
      Interior.charge hc hκ hq s (layers hκ hq Y n) j := by
  apply LinearMap.ext
  intro f
  rw [update,LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,
    Update.Dual.reading_apply,Update.posterior_zero,Update.Dual.reading_apply,
    Update.response_first hc p₀ p₁ ht]
  rfl

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
