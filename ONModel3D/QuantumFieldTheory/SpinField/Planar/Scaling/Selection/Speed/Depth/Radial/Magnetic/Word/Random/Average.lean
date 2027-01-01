module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Kernel

/-! Auxiliary draws on both sides of a conditional pair can be averaged before testing its exchange error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

open WordJet.Shield (mix total twin mass)
namespace Kernel
variable (F : Kernel Ω I)

def mean (G : Ω × I → Ω × I → ℝ) (x y : Ω) :=
  ∑ i, ∑ j, F.mass x i * F.mass y j * G (x,i) (y,j)

omit [Fintype Ω] in
theorem bound {G : Ω × I → Ω × I → ℝ} {T : ℝ} (h : ∀ x y, |G x y| ≤ T) (x y : Ω) :
    |F.mean G x y| ≤ T := by
  let H (i j) := F.mass x i * F.mass y j
  have h₁ : ∑ i, ∑ j, H i j * T = T := by
    simp only [H,← sum_mul,← mul_sum,F.one,mul_one,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans_eq h₁)
  intro i _
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  have hn : 0 ≤ H i j := mul_nonneg (F.nonneg ..) (F.nonneg ..)
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h _ _) hn

theorem fiber (q : Ω → ℝ) (b : Ω → B) (x : Ω × I) :
    Shield.mass univ (F.law q) (b ∘ Prod.fst) x = Shield.mass univ q b x.1 := by
  have h := F.first q (fun y => if b y = b x.1 then 1 else 0)
  simpa only [Shield.mass,sum_filter,Function.comp_apply,mul_ite,mul_one,mul_zero] using h

theorem twin_eq (q : Ω → ℝ) (b : Ω → B) (x y : Ω × I) :
    twin univ (F.law q) (b ∘ Prod.fst) x y =
      twin univ q b x.1 y.1 * (F.mass x.1 x.2 * F.mass y.1 y.2) := by
  simp only [twin,Shield.kernel,F.fiber,Function.comp_apply,law]
  split <;> ring

theorem total_eq (q : Ω → ℝ) (b : Ω → B) (G : Ω × I → Ω × I → ℝ) :
    total univ (F.law q) (b ∘ Prod.fst) G = total univ q b (F.mean G) := by
  simp only [total,Fintype.sum_prod_type,F.twin_eq,mean,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [mul_assoc]

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
