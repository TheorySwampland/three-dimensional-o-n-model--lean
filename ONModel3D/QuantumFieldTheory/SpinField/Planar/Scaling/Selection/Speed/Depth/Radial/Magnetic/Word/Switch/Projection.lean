module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Record

/-! Reattaching a conditional row preserves the exact previous marginal. Reattaching the original row also preserves the new one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

variable (p q : Record Y I J)
    (f : Y × I × J → ℝ) (b : Y → ℝ) (c : Y × I → ℝ) (a : Y × J → ℝ)

namespace Record

theorem push_past : Push q.full q.past (fun o => (o.1,o.2.2)) := by
  intro g
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,q.right]

theorem push_fresh : Push q.full q.fresh (fun o => (o.1,o.2.1)) := by
  intro g
  simp only [Fintype.sum_prod_type,← sum_mul,q.left]

theorem push_base : Push q.full q.base Prod.fst := by
  intro g
  simp only [Fintype.sum_prod_type,← sum_mul,q.left,q.bottom]

theorem keep : Push (q.adjoin p) q.past (fun o => (o.1,o.2.2)) := by
  intro g
  simp only [Fintype.sum_prod_type,adjoin]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,p.post_one,mul_one]

theorem keep_base : Push (q.adjoin p) q.base Prod.fst := by
  intro g
  refine (keep p q (fun o => g o.1)).trans ?_
  simp only [Fintype.sum_prod_type,← sum_mul,q.other]

theorem restore : Push (q.adjoin q) q.fresh (fun o => (o.1,o.2.1)) := by
  intro g
  simp only [Fintype.sum_prod_type,same,← sum_mul,q.back_one,one_mul]

theorem carry :
    (∑ o, |p.adjoin p o - q.adjoin p o * a (o.1,o.2.2)|) =
      error p.past q.past a := by
  simp only [error,Fintype.sum_prod_type,adjoin]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_right_comm (q.past (y,j)) _ (a (y,j)),← sub_mul,abs_mul,
    abs_of_nonneg (p.post_nonneg _),← mul_sum,p.post_one,mul_one]

theorem local_error :
    (∑ o, |q.adjoin q o * c (o.1,o.2.1) - q.adjoin p o * b o.1|) ≤
      error p.fresh q.fresh c + error p.base q.base b := by
  simp only [error,Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have he : |p.base y - q.base y * b y| =
      ∑ i, p.post (y,i) * |p.base y - q.base y * b y| := by
    rw [← sum_mul,p.post_one,one_mul]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show (∑ j, |q.adjoin q (y,i,j) * c (y,i) - q.adjoin p (y,i,j) * b y|) =
      |q.fresh (y,i) * c (y,i) - q.base y * p.post (y,i) * b y| by
    simp_rw [same,unpack]
    simp only [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (q.back_nonneg _),
      ← sum_mul,q.back_one,one_mul]]
  have hu : p.post (y,i) * p.base y = p.fresh (y,i) := div_mul_cancel₀ _ (p.pos _).ne'
  rw [show q.fresh (y,i)*c (y,i)-q.base y*p.post (y,i)*b y =
      -(p.fresh (y,i)-q.fresh (y,i)*c (y,i)) + p.post (y,i)*(p.base y-q.base y*b y) by
    rw [mul_sub (p.post _),hu]; ring]
  exact (abs_add_le ..).trans_eq (by rw [abs_neg,abs_mul,abs_of_nonneg (p.post_nonneg _)])

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
