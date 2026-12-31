module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two real Tomita conditions give the same translated
boundary value from above and below. A bounded horizontal period
strip then suffices for constancy on the whole plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Metric Set Complex

variable {F : ℂ → ℂ} {h B : ℝ}

theorem period (hs : ∀ z : ℂ, F (z + h*I) = F (z - h*I)) :
    Function.Periodic F ((2:ℂ)*h*I) := by
  intro z
  have he := hs (z + h*I)
  rw [add_sub_cancel_right,show z + h*I + h*I = z + 2*h*I by ring] at he
  exact he

theorem constant (hh : 0 < h) (hd : Differentiable ℂ F)
    (hp : Function.Periodic F ((2:ℂ)*h*I))
    (hb : ∀ z, |z.im| ≤ 2*h → ‖F z‖ ≤ B) (z w : ℂ) : F z = F w := by
  apply hd.apply_eq_apply_of_bounded
  apply (isBounded_closedBall (x := (0:ℂ)) (r := B)).subset
  rintro _ ⟨u,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  let n := ⌊u.im / (2*h)⌋
  let v := u - n • ((2:ℂ)*h*I)
  have he : F u = F v := by
    simpa only [v,sub_add_cancel] using hp.zsmul n v
  rw [he]
  apply hb
  have hv : v.im = u.im - (n:ℝ)*(2*h) := by
    simp [v,zsmul_eq_mul]
  rw [hv,abs_le]
  have hn : (n:ℝ)*(2*h) ≤ u.im :=
    (le_div_iff₀ (mul_pos two_pos hh)).mp (Int.floor_le _)
  have hq : u.im < ((n:ℝ)+1)*(2*h) :=
    (div_lt_iff₀ (mul_pos two_pos hh)).mp (Int.lt_floor_add_one _)
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
