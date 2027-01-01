module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single price combines the marginal density, the reference density and the marked conditional numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Finset TreeJet WordJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k n p : ℕ} {γ δ η M H X Z : ℝ} {f : I → Direction} {g : J → Direction}

theorem combined {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (p : ℕ) :
    (u+v+z)^p ≤ 3^p * (u^p + v^p + z^p) := by
  let M := max u (max v z)
  have h₁ : u ≤ M := le_max_left ..
  have h₂ : v ≤ M := (le_max_left ..).trans (le_max_right ..)
  have h₃ : z ≤ M := (le_max_right ..).trans (le_max_right ..)
  have he : u+v+z ≤ 3*M := by linarith only [h₁,h₂,h₃]
  refine (pow_le_pow_left₀ (by positivity) he p).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp := pow_nonneg hu p
  have hq := pow_nonneg hv p
  have hr := pow_nonneg hz p
  unfold M
  rcases max_choice u (max v z) with h|h
  · rw [h]; linarith only [hq,hr]
  rw [h]
  rcases max_choice v z with h|h <;> rw [h] <;> linarith only [hp,hq,hr]

theorem cost {q u z : Y → ℝ} {v : ℝ}
    (hq : ∀ o, 0 ≤ q o) (ht : ∑ o, q o = 1)
    (hu : ∀ o, 0 ≤ u o) (hv : 0 ≤ v) (hz : ∀ o, 0 ≤ z o) (hX : 8 ≤ X)
    (hs : (∑ o, q o * u o^p) ≤ X)
    (hr : v ≤ X^10) (hd : (∑ o, q o*z o^p) ≤ X^(5*p+2)) :
    (∑ o, q o*(u o+v+z o)^p) ≤ X^(11*p+3) := by
  have hx : 1 ≤ X := by linarith only [hX]
  have hm : X ≤ X^(10*p+2) := le_self_pow₀ hx (by omega)
  have hm' : v^p ≤ X^(10*p+2) :=
    (pow_le_pow_left₀ hv hr p).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx (by omega))
  have hn := hd.trans (pow_le_pow_right₀ hx (by omega : 5*p+2 ≤ 10*p+2))
  refine (sum_le_sum (s := univ) fun o _ => mul_le_mul_of_nonneg_left
    (combined (hu o) hv (hz o) p) (hq o)).trans ?_
  simp only [mul_left_comm (q _) ((3:ℝ)^p),← mul_sum]
  simp only [mul_add (q _),sum_add_distrib,← sum_mul,ht,one_mul]
  rw [show 11*p+3 = p + ((10*p+2)+1) by omega,pow_add X p,pow_succ X (10*p+2)]
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [hX]) _) ?_
    (add_nonneg (add_nonneg (sum_nonneg fun o _ => mul_nonneg (hq o)
      (pow_nonneg (hu o) _)) (pow_nonneg hv _))
        (sum_nonneg fun o _ => mul_nonneg (hq o) (pow_nonneg (hz o) _))) (by positivity)
  linarith only [hs,hm,hm',hn,mul_le_mul_of_nonneg_left hX
    (by positivity : 0 ≤ X^(10*p+2)),pow_nonneg (by positivity : 0 ≤ X) (10*p+2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
