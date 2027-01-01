module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two local metrics in the moving chart are uniformly comparable on the physical unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Refined.Stack
open Stack.Portal (place Rigid)
open scoped RealInnerProductSpace

variable {E C β θ a b U u s t ε r χ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {z : ℂ}

open Stack.Portal (lift den lifted_distance)
variable {w : ℂ}

theorem Packet.forward (h : Packet E C β θ a b U u s t ε g X Y Q T V M N) (hr : r ∈ widths)
    (z w : ℂ) :
    ‖physical θ Q r z - physical θ Q r w‖ ≤ 3*dist z w := by
  let o := orbit (θ,r)
  have ho : o ∈ Icc (1:ℝ) 3 := Bow.Fan.zoom h.tilt hr
  have hd (q : ℂ) : 4 ≤ den o q := le_add_of_nonneg_right (sq_nonneg _)
  have hh : 16 ≤ den o z * den o w :=
    (show (16:ℝ) = 4*4 by norm_num).le.trans
      (mul_le_mul (hd z) (hd w) (by norm_num) (by linarith only [hd z]))
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖Stack.Portal.lift o z - Stack.Portal.lift o w‖)
  rw [lifted_distance] at ht
  rw [physical,physical,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
  have hn := pow_le_pow_left₀ (zero_le_one.trans ho.1) ho.2 2
  linarith only [ht,mul_le_mul_of_nonneg_right hn (sq_nonneg ‖z-w‖)]

theorem Packet.backward (h : Packet E C β θ a b U u s t ε g X Y Q T V M N) (hr : r ∈ widths)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    dist z w ≤ 4*‖physical θ Q r z - physical θ Q r w‖ := by
  let o := orbit (θ,r)
  have ho : o ∈ Icc (1:ℝ) 3 := Bow.Fan.zoom h.tilt hr
  have hd (q : ℂ) (hq : ‖q‖ ≤ 1) : den o q ≤ 13 := by
    have he : ‖o • q‖ ≤ 3 := by
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans ho.1)]
      exact (mul_le_of_le_one_right (zero_le_one.trans ho.1) hq).trans ho.2
    unfold den
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]
  have hh := mul_le_mul (hd z hz) (hd w hw)
    (show 0 ≤ den o w by unfold den; positivity) (by norm_num)
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖Stack.Portal.lift o z - Stack.Portal.lift o w‖)
  rw [lifted_distance] at ht
  rw [physical,physical,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
  linarith only [ht,mul_le_mul_of_nonneg_right (one_le_pow₀ ho.1 (n := 2)) (sq_nonneg ‖z-w‖),
    sq_nonneg ‖Stack.Portal.lift o z-Stack.Portal.lift o w‖]

theorem component (x y : Space) : |x 1-y 1| ≤ ‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x-y) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
