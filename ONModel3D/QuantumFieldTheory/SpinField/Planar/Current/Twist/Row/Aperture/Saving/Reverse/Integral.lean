module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Join

/-! Integrate positive upper bounds for two arms stopped at
their first exits. The intermediate table remains available to
measure the expenditure on each arm. Only the initial vacuum
normalization is needed once the two arms are joined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


abbrev Middle (I : Type) := I × I → (I → ℝ) → Reading I

variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E]
    {g : Bridge.Graph I E} {H : I → Prop} {z : I × I} {q : I → ℝ}
    {f h : Middle I} {a b : ℝ≥0∞}

def total (g : Bridge.Graph I E) (H : I → Prop) (z : I × I) (q : I → ℝ) (f : Middle I) :=
  ∑ i, ∑ j, act (Cut.prefix g H z.1 i)
    (fun r => act (Cut.prefix g H z.2 j) (f (i,j) r) r) q

structure Covers (g : Bridge.Graph I E) (H : I → Prop) (z : I × I)
    (q : I → ℝ) (f : Middle I) (a : ℝ≥0∞) : Prop where
  inner : ∀ i r, Measurable (f i r)
  outer : ∀ i k, Measurable (fun r => act k (f i r) r)
  bound : total g H z q f ≤ a

namespace Covers

theorem add (hf : Covers g H z q f a) (hh : Covers g H z q h b) :
    Covers g H z q (fun i r s => f i r s + h i r s) (a+b) := by
  have he (i : I × I) (k : Kernel I) :
      (fun r => act k (fun s => f i r s + h i r s) r) =
      (fun r => act k (f i r) r + act k (h i r) r) :=
    funext fun r => act_add k (hf.inner i r) (h i r) r
  refine ⟨fun i r => (hf.inner i r).add (hh.inner i r),?_,?_⟩
  · intro i k
    rw [he]
    exact (hf.outer i k).add (hh.outer i k)
  refine le_trans (le_of_eq ?_) (add_le_add hf.bound hh.bound)
  simp only [total,he,act_add _ (hf.outer ..),Finset.sum_add_distrib]

theorem scale (hf : Covers g H z q f a) (c : ℝ≥0∞) :
    Covers g H z q (fun i r s => c * f i r s) (c*a) := by
  have he (i : I × I) (k : Kernel I) :
      (fun r => act k (fun s => c * f i r s) r) = (fun r => c * act k (f i r) r) :=
    funext fun r => act_scale k (hf.inner i r) c r
  refine ⟨fun i r => (hf.inner i r).const_mul _,?_,?_⟩
  · intro i k
    rw [he]
    exact (hf.outer i k).const_mul _
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hf.bound c)
  simp only [total,he,act_scale _ (hf.outer ..),Finset.mul_sum]

theorem sum {J : Type} (A : Finset J) {F : J → Middle I} {c : J → ℝ≥0∞}
    (hf : ∀ j ∈ A, Covers g H z q (F j) (c j)) :
    Covers g H z q (fun i r s => ∑ j ∈ A, F j i r s) (∑ j ∈ A, c j) := by
  have he (i : I × I) (k : Kernel I) :
      (fun r => act k (fun s => ∑ j ∈ A, F j i r s) r) =
      (fun r => ∑ j ∈ A, act k (F j i r) r) :=
    funext fun r => Marks.act_sum k A (f := fun j => F j i r)
      (fun j hj => (hf j hj).inner i r) r
  refine ⟨fun i r => Finset.measurable_fun_sum _ fun j hj => (hf j hj).inner i r,?_,?_⟩
  · intro i k
    rw [he]
    exact Finset.measurable_fun_sum _ fun j hj => (hf j hj).outer i k
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j hj => (hf j hj).bound)
  simp only [total,he]
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Marks.act_sum _ A (f := fun a r => act (Cut.prefix g H z.2 j) (F a (i,j) r) r)
    (fun a ha => (hf a ha).outer _ _) q

theorem mono (hf : Covers g H z q f a) (h : a ≤ b) : Covers g H z q f b :=
  ⟨hf.inner,hf.outer,hf.bound.trans h⟩

/-- The lower integrand may depend on the whole pair of middle
tables. Only values on their support have to be compared. -/
theorem control (hf : Covers g H z q f a) (hq : 0 ≤ q)
    (hh : ∀ i r s, 0 ≤ s → s ≤ r → r ≤ q → Z g s * h i r s ≤ f i r s) :
    two g H z q h ≤ a / Z g q := by
  rw [two,Cut.step_eq g H z.1 q (fun i r => step g H z.2 r fun e s => h (i,e.2) r s)]
  refine ENNReal.div_le_div_right (le_trans ?_ hf.bound) _
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Marks.act_sum _ Finset.univ
    (f := fun j r => act (Cut.prefix g H z.2 j) (f (i,j) r) r)
    (fun j _ => hf.outer _ _)]
  refine Marks.below _ hq fun r hr hq' => ?_
  rw [Pi.mul_apply,Cut.step_eq g H z.2 r (fun j => h (i,j) r),
    ENNReal.mul_div_cancel (Z_pos g r).ne' (Z_top g r)]
  exact Finset.sum_le_sum fun j _ => Marks.below _ hr fun s hs hs' => hh _ r s hs hs' hq'

end Covers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
