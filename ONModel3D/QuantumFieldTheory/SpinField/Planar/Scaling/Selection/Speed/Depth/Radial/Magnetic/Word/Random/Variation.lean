module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Noise

/-! Test the exchange estimate by the sign of the conditional-product discrepancy to control its full variation. -/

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

variable (w : B × I × J → ℝ)

def left (b : B) (i : I) := ∑ j, w (b,i,j)
def right (b : B) (j : J) := ∑ i, w (b,i,j)
def delta (b : B) (i : I) (j : J) :=
  w (b,i,j) - right w b j * left w b i / base w Prod.fst b

theorem flipped (F : B × I × J → ℝ) :
    total univ w Prod.fst (fun x y => F (Ring.swap x y)) =
      ∑ b, ∑ i, ∑ j, right w b j * left w b i / base w Prod.fst b * F (b,i,j) := by
  rw [total_prod]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_prod_type,Ring.swap,left,right,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem variation (hw : ∀ x, 0 ≤ w x)
    (h : mix univ w Prod.fst Ring.swap δ) :
    ∑ b, ∑ i, ∑ j, |delta w b i j| ≤ δ := by
  let F (x : B × I × J) := if 0 ≤ delta w x.1 x.2.1 x.2.2 then (1:ℝ) else -1
  have he (b i j) : |delta w b i j| = delta w b i j * F (b,i,j) := by
    unfold F
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  specialize h 1 zero_le_one (fun x _ => F x) (fun x _ => by unfold F; split <;> simp)
  have ht : total univ w Prod.fst (fun x _ => F x) = ∑ x, w x * F x :=
    Shield.twin_left (fun x _ => hw x) Prod.fst F
  rw [one_mul,ht,flipped,Fintype.sum_prod_type] at h
  simp_rw [he]
  refine le_trans ?_ ((le_abs_self _).trans h)
  simp only [Fintype.sum_prod_type,delta,sub_mul,sum_sub_distrib]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
