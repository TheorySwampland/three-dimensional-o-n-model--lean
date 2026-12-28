module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Barrier

/-! Peel the first holding interval off a word that avoids the
protected set. The zero-jump word survives exactly on the diagonal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian.Bridge NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : NonGaussian.Bridge.Graph I E)
    {B : I → Prop} {a : I} {F : Reading I}

private theorem start (B : I → Prop) (a x : I) (F : Reading I) (q : I → ℝ) :
    act (restricted g B a x) F q =
      ∑' w, restricted g B a x (a::w) * integrate (a::w) F q := by
  rw [act,tsum_list,show restricted g B a x [] = 0 by simp [restricted,bare],zero_mul,
    zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro i _ hi
  simp [restricted,bare,hi]

private theorem next_word (ha : ¬B a) (x j : I) (w : List I) :
    restricted g B a x (a::j::w) =
      ENNReal.ofReal (g.jump a j) * restricted g B j x (j::w) := by
  have he : (∀ i ∈ a::j::w, ¬B i) ↔ ∀ i ∈ j::w, ¬B i := by
    rw [List.forall_mem_cons,and_iff_right ha]
  simp only [restricted,he,bare,finish_cons,rate,eq_self,true_and,mul_ite,mul_zero]

private theorem first_sum (ha : ¬B a) (x : I) (F : Reading I) (p : I → ℝ) :
    (∑' w, restricted g B a x (a::w) * integrate w F p) =
      (if x = a then F p else 0) +
        ∑ j, ENNReal.ofReal (g.jump a j) * act (restricted g B j x) F p := by
  rw [tsum_list]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · by_cases hx : x = a
    · subst x
      simp [restricted,bare,ha,rate,integrate]
    simp [restricted,bare,hx,Ne.symm hx]
  rw [start,← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by rw [next_word _ ha,mul_assoc]

theorem first (ha : ¬B a) (x : I) (hf : Measurable F) (q : I → ℝ) :
    act (restricted g B a x) F q =
      primitive a (fun p => (if x=a then F p else 0) +
        ∑ j, ENNReal.ofReal (g.jump a j) * act (restricted g B j x) F p) q := by
  rw [start,← funext (first_sum g ha x F)]
  let H := fun (w : List I) (p : I → ℝ) => restricted g B a x (a::w) * integrate w F p
  have hm (w : List I) : Measurable (H w) := (measurable_integrate w hf).const_mul _
  refine Eq.trans ?_ (integrate_sum [a] hm q).symm
  exact tsum_congr fun w => (integrate_smul [a] (measurable_integrate w hf) _ q).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
