module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair

/-! The two endpoint draws are independent signed finite sums.
They commute with each other, with the average over stacks and with
the two-coordinate evaluation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Collision.Evolution (draw combine sum_power)
open Replica.Free (Dose Legs)

variable {I : Type}

theorem draw_add (x : Dose) (i j : ℕ) (F G : Legs → ℝ) :
    draw x i j (fun U => F U + G U) = draw x i j F + draw x i j G := by
  simp only [draw, Cloud.sample_add]

theorem draw_const_mul (x : Dose) (i j : ℕ) (c : ℝ) (F : Legs → ℝ) :
    draw x i j (fun U => c * F U) = c * draw x i j F := by
  simp only [draw, Cloud.sample_const_mul]

theorem draw_sum (x : Dose) (i j : ℕ) (D : I →₀ ℝ) (F : I → Legs → ℝ) :
    draw x i j (fun U => Cloud.sum D (fun t => F t U)) =
      Cloud.sum D (fun t => draw x i j (F t)) := by
  simpa only [sum_power] using Cloud.sum_comm (Cloud.power x i j) D (fun u t => F t u.1)

theorem draw_comm (x y : Dose) (i j l m : ℕ) (F : Legs → Legs → ℝ) :
    draw x i j (fun U => draw y l m (F U)) =
      draw y l m (fun V => draw x i j (fun U => F U V)) := by
  simpa only [sum_power] using Cloud.sum_comm (Cloud.power x i j) (Cloud.power y l m)
    (fun u v => F u.1 v.1)

theorem draw_combine (x : Dose) (i j : ℕ) (e : Bool) (k : ℕ) (v : ℝ × ℝ)
    (F : Legs → ℕ → ℕ → ℝ) :
    draw x i j (fun U => combine e k v (F U)) =
      combine e k v (fun l m => draw x i j (fun U => F U l m)) := by
  simp only [combine, draw_add, draw_const_mul]

theorem sum_combine (D : I →₀ ℝ) (e : Bool) (k : ℕ) (v : ℝ × ℝ) (F : I → ℕ → ℕ → ℝ) :
    Cloud.sum D (fun t => combine e k v (F t)) =
      combine e k v (fun l m => Cloud.sum D (fun t => F t l m)) := by
  simp only [combine, Cloud.sum_add_fun, Cloud.sum_const_mul]

theorem product_swap (k : ℕ) (v w : ℝ × ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    product k v w F =
      combine true k w (fun l m => combine false 0 v (fun i j => F i j l m)) := by
  unfold product combine
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
