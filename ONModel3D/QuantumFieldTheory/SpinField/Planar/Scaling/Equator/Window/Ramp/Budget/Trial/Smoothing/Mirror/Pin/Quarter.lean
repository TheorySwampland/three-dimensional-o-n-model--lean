module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Swap
import Mathlib.Tactic.Ring

/-! A quarter turn changes the sign of the two-color insertion
at one end. Its unrotated and rotated sums have opposite signs, so
their difference controls the first sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

theorem paired_quarter (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) (i j i' j' : V) :
    (∑ u, ∑ v, ∑ w, ∑ z, sign (u i) * sign (v j) * sign (w i') * sign (z j') *
      even S T (graphWeight x y (outside (S ∪ T) x y J))
        (angle a f g u v) (spin quarter (angle b h k w z))) =
    - word S T x y J a (spin quarter b) f g k h i j j' i' := by
  rw [word_even]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_bijective reverse reversal.bijective _ _ fun z =>
    Finset.sum_congr rfl fun w _ => ?_
  have he : spin quarter (angle b h k w z) = angle (spin quarter b) k h (reverse z) w :=
    angle_quarter b h k w z
  rw [he,rev_sign]
  ring

variable {f g h k : V → V} {i j i' j' : V}

theorem word_le (hd : Disjoint S T) (hs : Separate S T x y J)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hor : Rotates S T (graphWeight x y J) L)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (hi : i ∈ S) (hj : j ∈ S) (hi' : i' ∈ T) (hj' : j' ∈ T) (a b : V → Circle) :
    |word S T x y J a b f g h k i j i' j'| ≤
      (Real.exp L - 1) * total S T x y J a b f g h k := by
  rw [abs_of_nonneg (word_nonneg x y hd hJ hf hg hh hk hi hj hi' hj' a b)]
  have hq := word_nonneg x y hd hJ hf hg hk hh hi hj hj' hi' a (spin quarter b)
  refine (le_add_of_nonneg_right hq).trans ?_
  rw [← sub_neg_eq_add]
  rw [← paired_quarter,word_even,total_even]
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun z _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  have hsign (r : Bool) : |sign r| = 1 := by cases r <;> simp [sign]
  simp only [abs_mul,hsign,one_mul]
  exact (hor.both hd hs).change hL (angle a f g u v) (angle b h k w z) quarter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
