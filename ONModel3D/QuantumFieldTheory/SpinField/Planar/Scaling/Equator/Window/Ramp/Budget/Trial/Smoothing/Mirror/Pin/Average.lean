module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
import Mathlib.Tactic.Ring

/-! In the sum over the signs of a terminal, both the constant
test and a pair of marked colors are unchanged by a half turn. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type}

abbrev reverse (u : V → Bool) := fun i => !(u i)

theorem reversal : Function.Involutive (reverse (V := V)) :=
  fun _ => funext fun _ => Bool.not_not _

theorem rev_sign (u : V → Bool) (i : V) : sign (reverse u i) = -sign (u i) := by
  cases h : u i <;> simp [reverse,h,sign]

variable [Fintype V] [DecidableEq V]

theorem average (S T : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle)
    (h k : V → V) (F : (V → Bool) → (V → Bool) → ℝ)
    (he : ∀ w z, F (reverse w) (reverse z) = F w z) :
    (∑ w, ∑ z, F w z * even S T W a (angle b h k w z)) =
      ∑ w, ∑ z, F w z * joint S T W a (angle b h k w z) := by
  have hi : (∑ w, ∑ z, F w z * joint S T W a (-angle b h k w z)) =
      ∑ w, ∑ z, F w z * joint S T W a (angle b h k w z) := by
    have hb := (reversal (V := V)).bijective
    refine Fintype.sum_bijective reverse hb _ _ fun w =>
      Fintype.sum_bijective reverse hb _ _ fun z => ?_
    rw [he]
    change _ = _ * joint S T W a (angle b h k (fun i => !(w i)) (fun i => !(z i)))
    rw [angle_neg]
  simp only [even_eq,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib,hi,
    ← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

variable [Fintype E]
    (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V)

theorem total_even :
    total S T x y J a b f g h k =
      ∑ u, ∑ v, ∑ w, ∑ z, even S T (graphWeight x y (outside (S ∪ T) x y J))
        (angle a f g u v) (angle b h k w z) := by
  symm
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simpa only [one_mul] using average S T (graphWeight x y (outside (S ∪ T) x y J))
    (angle a f g u v) b h k (fun _ _ => 1) (fun _ _ => rfl)

theorem word_even (i j i' j' : V) :
    word S T x y J a b f g h k i j i' j' =
      ∑ u, ∑ v, ∑ w, ∑ z, sign (u i) * sign (v j) * sign (w i') * sign (z j') *
        even S T (graphWeight x y (outside (S ∪ T) x y J))
          (angle a f g u v) (angle b h k w z) := by
  symm
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact average S T _ _ _ _ _
    (fun w z => sign (u i) * sign (v j) * sign (w i') * sign (z j'))
    (fun w z => by simp only [rev_sign,mul_neg,neg_mul,neg_neg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
