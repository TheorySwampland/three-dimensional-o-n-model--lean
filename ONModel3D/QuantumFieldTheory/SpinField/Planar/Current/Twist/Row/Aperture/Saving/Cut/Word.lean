module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! First-exit words and two marked arms in the normalization of the ordinary bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

/-- The first exit has been seen, but its holding time has not. -/
def «prefix» (D : I → Prop) (a z : I) (u : List I) : ℝ≥0∞ :=
  if First D a (u,z) then bare g a z (u++[z]) else 0

/-- Two complete arms sharing one vacuum. Both lists include the
marked root and the terminal vertex. -/
def pair (q : I → ℝ) (x a b : I) (F : Reading I) (u v : List I) : ℝ≥0∞ :=
  bare g x a u * bare g x b v * integrate u (integrate v (Z g * F)) q / Z g q

theorem step_eq (D : I → Prop) (x : I) (q : I → ℝ) (F : I → Reading I) :
    step g D x q (fun e => F e.2) =
      (∑ z, act (Cut.prefix g D x z) (Z g * F z) q) / Z g q := by
  rw [step,tsum_prod',tsum_comm,tsum_fintype,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [act,← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  by_cases h : First D x (u,z) <;>
    simp only [Cut.prefix,move,h,ite_true,ite_false,div_eq_mul_inv,mul_assoc,zero_mul]

omit [Fintype I] in
theorem bare_join (a b z : I) (u v : List I) :
    bare g a b (u ++ z :: v) = bare g a z (u++[z]) * bare g z b (z::v) := by
  rw [Signed.bare_cut,← Chain.Site.bare_reverse g z a (u++[z])]
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]

theorem tsum_start (x b : I) (H : List I → ℝ≥0∞)
    (hh : ∀ w, bare g x b w = 0 → H w = 0) :
    (∑' w, H w) = ∑' w, H (x::w) := by
  rw [tsum_list,hh [] rfl,zero_add,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  intro i _ hi
  exact tsum_eq_zero_iff.mpr fun w => hh _ (by simp [bare,hi])

omit [Fintype I] in
theorem head_of_bare {x b : I} {w : List I} (h : bare g x b w ≠ 0) :
    w.head? = some x := by
  cases w with
  | nil => exact (h rfl).elim
  | cons i w =>
    by_cases hi : i = x
    · exact congrArg some hi
    · exact (h (by simp [bare,hi])).elim

omit [Fintype I] in
theorem last_of_bare {x b : I} {w : List I} (h : bare g x b w ≠ 0) :
    w.getLast? = some b := by
  cases w with
  | nil => exact (h rfl).elim
  | cons i w =>
    by_cases hi : finish i w = b
    · rw [finish_last,hi]
    · exact (h (by simp [bare,hi])).elim

theorem act_act (P Q : Kernel I) (hF : Measurable F) (q : I → ℝ) :
    act P (act Q F) q = ∑' u, ∑' v, P u * Q v * integrate (u++v) F q := by
  have hm (v) : Measurable fun r => Q v * integrate v F r :=
    (measurable_integrate v hF).const_mul _
  rw [act]
  refine tsum_congr fun u => ?_
  unfold act
  rw [integrate_sum u hm,← ENNReal.tsum_mul_left]
  exact tsum_congr fun v => by
    rw [integrate_smul u (measurable_integrate v hF), Signed.integrate_append,mul_assoc]

theorem pair_move (q : I → ℝ) (x a b : I) (F : Reading I) (u v : List I) :
    pair g q x a b F u v =
      bare g x a u * bare g x b v * move g (u++v) F q := by
  simp only [pair,move,Signed.integrate_append,div_eq_mul_inv,mul_assoc]

theorem pair_sum (q : I → ℝ) (x a b : I) (hF : Measurable F) :
    (∑' u, ∑' v, pair g q x a b F u v) =
      act (bare g x a) (act (bare g x b) (Z g * F)) q / Z g q := by
  rw [act_act _ _ ((measurable_Z g).mul hF)]
  simp only [pair, Signed.integrate_append,div_eq_mul_inv,ENNReal.tsum_mul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
