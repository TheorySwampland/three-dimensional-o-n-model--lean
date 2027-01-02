module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Mass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Take the alternating difference before taking absolute values. Every changed site pays the deviation of its local weight from one, even when the retained test depends on all letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open scoped Classical

variable {I Ω : Type} [Fintype Ω] {a : I → Ω → ℝ} {p : Ω → ℝ} {E X : Finset I}

def difference (a : I → Ω → ℝ) (p g : Ω → ℝ) (E X : Finset I) :=
  ∑ Y ∈ X.powerset, (-1:ℝ)^(X \ Y).card *
    read a (fun x => p x * g x) (E ∪ Y)

theorem difference_eq (a : I → Ω → ℝ) (p g : Ω → ℝ) (hd : Disjoint E X) :
    difference a p g E X =
      read a (fun x => p x * (g x * ∏ i ∈ X, (a i x - 1))) E := by
  unfold difference read
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [sub_eq_add_neg]
  rw [prod_add (fun i => a i x) (fun _ => -1) X,mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun Y hY => ?_
  rw [prod_union (hd.mono_right (mem_powerset.mp hY)),prod_const]
  ring

theorem difference_bound (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hu : ∀ i x, |a i x - 1| ≤ δ)
    (hd : Disjoint E X) {g : Ω → ℝ} (hg : ∀ x, |g x| ≤ B) :
    |difference a p g E X| ≤ B * (2*δ)^X.card * read a p (E ∪ X) := by
  rw [difference_eq a p g hd]
  refine domination ha hp hd fun x => ?_
  have hl (i : I) : |a i x - 1| ≤ 2*δ*a i x := by
    apply (hu i x).trans
    rw [mul_comm 2 δ,mul_assoc]
    exact le_mul_of_one_le_right hδ (by linarith only [ha i x])
  rw [abs_mul,Finset.abs_prod,mul_assoc,← prod_const (s := X),← prod_mul_distrib]
  exact mul_le_mul (hg x) (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hl i))
    (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hg x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
