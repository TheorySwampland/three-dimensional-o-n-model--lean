module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Increment
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! In a coefficient of the increment the prefix is needed only through the previous degree. The newly exposed factor has constant coefficient one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Finset PowerSeries WordJet
open scoped Classical

variable {Ω : Type} [Fintype Ω] {q : Ω → ℝ} {p k : ℕ} {M t : ℝ}

theorem mixed (hq : ∀ x, 0 ≤ q x) (hM : 0 ≤ M) {a b : Ω → ℝ}
    (ha : ∑ x, q x * |a x|^(p*2) ≤ M)
    (hb : ∑ x, q x * |b x|^(p*2) ≤ M) :
    ∑ x, q x * |a x * b x|^p ≤ M := by
  simp only [abs_mul,mul_pow]
  apply le_of_sq_le_sq _ hM
  have hw := Refine.weighted_square (s := univ) (fun x _ => hq x)
    (fun x => |a x|^p) (fun x => |b x|^p)
  simp only [← pow_mul] at hw
  rw [sq M]
  exact hw.trans (mul_le_mul ha hb
    (sum_nonneg fun x _ => mul_nonneg (hq x) (by positivity)) hM)

theorem lower (k : ℕ) (f g : Direction) (hg : coeff 0 g = 1) :
    coeff (k+1) (f * (g - 1)) =
      ∑ d ∈ range (k+1), coeff d f * coeff (k+1-d) g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [map_sub,coeff_one,Nat.sub_self,hg,ite_true,sub_self,mul_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have ht : k+1-i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hi))
  rw [ite_eq_right ht,sub_zero]

theorem convolution (hq : ∀ x, 0 ≤ q x) (hM : 0 ≤ M)
    (f g : Ω → Direction) (h₀ : ∀ x, coeff 0 (g x) = 1)
    (hf : ∀ d ≤ k, ∑ x, q x * |coeff d (f x)|^(p*2) ≤ M)
    (hg : ∀ d ≤ k+1, ∑ x, q x * |coeff d (g x)|^(p*2) ≤ M) :
    ∑ x, q x * |coeff (k+1) (f x * (g x - 1))|^p ≤ (k+1:ℝ)^(p+1) * M := by
  let v (x : Ω) (d : ℕ) := coeff d (f x) * coeff (k+1-d) (g x)
  have hw := sum_moment (fun x _ => hq x) (nonempty_range_add_one (n := k))
    (fun x d => |v x d|) (fun _ _ _ _ => abs_nonneg _) (d := p) (K := M)
    (fun d hd => mixed hq hM (hf d (mem_range_succ_iff.mp hd)) (hg _ (Nat.sub_le _ _)))
  rw [card_range,Nat.cast_succ] at hw
  refine le_trans ?_ hw
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hq x)
  rw [lower _ _ _ (h₀ x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
