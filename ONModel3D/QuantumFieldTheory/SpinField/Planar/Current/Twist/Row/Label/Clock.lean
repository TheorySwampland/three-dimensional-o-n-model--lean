module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! Moments of the total time in a window on a single complete
bridge. Every quantity includes both external amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Arrival (four)

variable {I E α : Type} [Fintype I] [Fintype E]
    (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)

def clock (r : I → ℝ) : ℝ := ∑ i ∈ D, (q (P i) - r (P i))

omit [Fintype I] in
theorem continuous_clock : Continuous (clock q D P) :=
  continuous_finsetSum _ fun _ _ => continuous_const.sub (continuous_apply _)

variable [DecidableEq I] (y v : I)

def diagonal : ℝ := ∑ i ∈ D, four G y v (P i) (P i) q

def pairs : ℝ := ∑ i ∈ D, ∑ j ∈ D, four G y v (P i) (P j) q

def second : ℝ := see G q y v (fun r => (clock q D P r)^2)

theorem first_moment (hq : 0 ≤ q) :
    see G q y v (clock q D P) = diagonal G q D P y v / 2 := by
  unfold clock diagonal
  rw [Chain.see_sum G hq y v D (f := fun i r => q (P i) - r (P i))
    (fun _ => continuous_const.sub (continuous_apply _)), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ =>
    (Chain.time_law G hq y v (P i)).trans (congrArg (· / 2)
      (Sector.residual_pair G hq y v (P i)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
