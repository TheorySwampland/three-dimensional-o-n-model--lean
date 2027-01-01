module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Push

/-! Independent labels used to fill the center of a shell do not affect the conditional exchange error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

open UniqueCFT.Report (Law)
open Magnetic.Word.Cross (noise forget base base_prod noise_base)
open WordJet.Shield (mix total)
variable {A : Type} [Fintype A] [Fintype B]

theorem total_prod (q : B × Ω → ℝ) (F : B × Ω → B × Ω → ℝ) :
    total univ q Prod.fst F =
      ∑ b, ∑ i, ∑ j, (q (b,i) * (base q Prod.fst b)⁻¹ * q (b,j)) * F (b,i) (b,j) := by
  simp only [total,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp only [Shield.twin,Shield.kernel,ite_true,mul_assoc,base,Shield.mass]
  intro a _ hab
  simp [Shield.twin,Shield.kernel,hab]

theorem noise_total (p : Law A) (q : B × Ω → ℝ) (F : B × Ω → B × Ω → ℝ) :
    total univ (noise p q) Prod.fst (fun x y => F (forget x) (forget y)) =
      total univ q Prod.fst F := by
  rw [total_prod,total_prod,Fintype.sum_prod_type]
  conv_rhs =>
    rw [← one_mul (∑ _, _),← p.total,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [noise_base,mul_inv]
  simp only [noise,forget]
  field_simp [(p.positive a).ne']

theorem noise_mix {p : Law A} {q : B × I × J → ℝ}
    (h : mix univ (noise p q) Prod.fst Ring.swap δ) :
    mix univ q Prod.fst Ring.swap δ := by
  intro T hT G hG
  specialize h T hT (fun x y => G (forget x) (forget y)) (fun x y => hG ..)
  rw [noise_total] at h
  rw [← noise_total p q (fun x y => G (Ring.swap x y) (Ring.swap y x))]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
