module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Variation

/-! Conditional laws of the newly read letters given the report. Only report masses have to be strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

def error (p q a : Ω → ℝ) := ∑ x, |p x - q x * a x|

def size (q a : Ω → ℝ) (d : ℕ) := ∑ x, q x * |a x|^d

structure Record (Y I J : Type) [Fintype I] [Fintype J] where
  full : Y × I × J → ℝ
  base : Y → ℝ
  fresh : Y × I → ℝ
  past : Y × J → ℝ
  nonneg : ∀ x, 0 ≤ full x
  pos : ∀ y, 0 < base y
  left : ∀ y i, ∑ j, full (y,i,j) = fresh (y,i)
  right : ∀ y j, ∑ i, full (y,i,j) = past (y,j)
  bottom : ∀ y, ∑ i, fresh (y,i) = base y

namespace Record

variable (q p : Record Y I J)

def post (o : Y × I) := q.fresh o / q.base o.1
def back (o : Y × J) := q.past o / q.base o.1
def adjoin (o : Y × I × J) := q.past (o.1,o.2.2) * p.post (o.1,o.2.1)

omit [Fintype Y] in
theorem other (y : Y) : ∑ j, q.past (y,j) = q.base y := by
  simp_rw [← q.right]
  rw [sum_comm]
  simp_rw [q.left,q.bottom]

omit [Fintype Y] in
theorem past_nonneg (o : Y × J) : 0 ≤ q.past o := by
  rcases o with ⟨y,j⟩
  rw [← q.right]
  exact sum_nonneg fun _ _ => q.nonneg _

omit [Fintype Y] in
theorem fresh_nonneg (o : Y × I) : 0 ≤ q.fresh o := by
  rcases o with ⟨y,i⟩
  rw [← q.left]
  exact sum_nonneg fun _ _ => q.nonneg _

omit [Fintype Y] in
theorem post_nonneg (o : Y × I) : 0 ≤ q.post o :=
  div_nonneg (q.fresh_nonneg o) (q.pos _).le

omit [Fintype Y] in
theorem back_nonneg (o : Y × J) : 0 ≤ q.back o :=
  div_nonneg (q.past_nonneg o) (q.pos _).le

omit [Fintype Y] in
theorem adjoin_nonneg (o : Y × I × J) : 0 ≤ q.adjoin p o :=
  mul_nonneg (q.past_nonneg _) (p.post_nonneg _)

omit [Fintype Y] in
theorem post_one (y : Y) : ∑ i, q.post (y,i) = 1 := by
  rw [show (fun i => q.post (y,i)) = fun i => q.fresh (y,i) / q.base y from rfl,
    ← sum_div,q.bottom,div_self (q.pos y).ne']

omit [Fintype Y] in
theorem back_one (y : Y) : ∑ j, q.back (y,j) = 1 := by
  simp only [back,← sum_div,q.other,div_self (q.pos _).ne']

omit [Fintype Y] in
theorem unpack (y : Y) (i : I) (j : J) :
    q.adjoin p (y,i,j) = q.back (y,j) * (q.base y * p.post (y,i)) := by
  unfold adjoin back
  dsimp only
  rw [← mul_assoc,div_mul_cancel₀ _ (q.pos _).ne']

omit [Fintype Y] in
theorem same (y : Y) (i : I) (j : J) :
    q.adjoin q (y,i,j) = q.back (y,j) * q.fresh (y,i) := by
  rw [unpack,post]
  exact congrArg (q.back (y,j) * ·) (mul_div_cancel₀ _ (q.pos _).ne')

theorem separation (h : Shield.mix univ q.full Prod.fst Ring.swap δ) :
    ∑ x, |q.full x - q.adjoin q x| ≤ δ := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Random.variation q.full q.nonneg h)
  refine sum_le_sum fun y _ => ?_
  rw [Fintype.sum_prod_type]
  have he : Cross.base q.full Prod.fst y = q.base y := by
    rw [Cross.base_prod,Fintype.sum_prod_type]
    simp_rw [q.left,q.bottom]
  simp only [Random.delta,Random.left,Random.right,q.left,q.right,he,
    adjoin,post,mul_div_assoc]
  exact le_rfl

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
