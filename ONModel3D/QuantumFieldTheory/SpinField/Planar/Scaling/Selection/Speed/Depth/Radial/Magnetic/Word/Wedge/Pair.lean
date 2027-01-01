module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both factors use the same transition and formal direction. The two copies of the real ring law are independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

def both (p : I → ℝ) (v : I → I → ℝ) := ∑ i, p i * ∑ j, p j * v i j

theorem both_mono {p : I → ℝ} {u v : I → I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, u i j ≤ v i j) : both p u ≤ both p v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (hp j)) (hp i)

theorem both_add (p : I → ℝ) (v w : I → I → ℝ) :
    both p (fun i j => v i j + w i j) = both p v + both p w := by
  simp only [both,mul_add,sum_add_distrib]

theorem both_scale (p : I → ℝ) (c : ℝ) (v : I → I → ℝ) :
    both p (fun i j => c*v i j) = c*both p v := by
  simp only [both,mul_sum,mul_left_comm c]

theorem both_tensor (p : I → ℝ) (v w : I → ℝ) :
    both p (fun i j => v i*w j) = (∑ i, p i*v i)*(∑ j, p j*w j) := by
  rw [both,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable (Q T P)

theorem average (ho : ∀ o, 0 < Q.charge T o) (v : I → ℝ) :
    ∑ o, Q.charge T o * ∑ i, Q.conditional T P o i * v i = ∑ i, Q.charge P i * v i := by
  simp only [Model.conditional,mul_sum,← mul_assoc,mul_div_cancel₀ _ (ho _).ne']
  rw [sum_comm]
  simp only [← sum_mul,Q.right]

theorem through (ho : ∀ o, 0 < Q.charge T o) (w : I → I → ℝ) :
    both (Q.charge T) (fun x y =>
      ∑ i, Q.conditional T P x i * ∑ j, Q.conditional T P y j * w i j) =
      both (Q.charge P) w := by
  unfold both
  have hi (x : J) :
      (∑ y, Q.charge T y * ∑ i, Q.conditional T P x i * ∑ j, Q.conditional T P y j * w i j) =
      ∑ i, Q.conditional T P x i * ∑ j, Q.charge P j * w i j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← mul_sum,← average Q T P ho (w i)]
    simp only [mul_sum,mul_left_comm (Q.conditional T P x i)]
  simp_rw [hi]
  exact average Q T P ho (fun i => ∑ j, Q.charge P j * w i j)

def area (n : ℕ) (r : ℝ) (f g : I → Direction) :=
  both (Q.charge P) (fun i j => testNorm n r (wedge f g i j))

def previous (n : ℕ) (r : ℝ) (f g : I → Direction) :=
  both (Q.charge P) (fun i j => lower n r (wedge f g i j))

theorem previous_zero (r : ℝ) (f g : I → Direction) : previous Q P 0 r f g = 0 := by
  simp [previous,both,lower]

theorem previous_succ (n : ℕ) (r : ℝ) (f g : I → Direction) :
    previous Q P (n+1) r f g = area Q P n r f g := by
  simp only [previous,area,lower_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
