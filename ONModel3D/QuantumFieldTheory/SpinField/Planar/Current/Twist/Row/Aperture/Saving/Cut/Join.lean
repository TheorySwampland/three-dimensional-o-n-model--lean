module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.First
import Mathlib.Tactic.Ring

/-! Recovery of one outgoing arm, with or without a time mark on the part already read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

private theorem join_weight (D : I → Prop) (x b : I) (P : Kernel I)
    (hp : ∀ u v, P u ≤ P (u++v)) (hF : Measurable F) (q : I → ℝ) :
    (∑ z, act (fun u => Cut.prefix g D x z u * P u) (act (bare g z b) F) q) ≤
      act (fun u => bare g x b u * P u) F q := by
  have h := decompose_hit g D x b (fun w => integrate w F q * P w)
  rw [tsum_prod',tsum_comm,tsum_fintype] at h
  refine le_trans ?_ (h.le.trans ?_)
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [act_act _ _ hF]
    refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
    refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (hp u v)
      (Cut.prefix g D x z u)) (bare g z b v)) (integrate (u++v) F q)).trans_eq ?_
    ring
  · refine tsum_le_tsum fun w => ?_
    split
    · exact le_of_eq (by ring)
    · exact zero_le

theorem join_le (D : I → Prop) (x b : I) (hF : Measurable F) (q : I → ℝ) :
    (∑ z, act (Cut.prefix g D x z) (act (bare g z b) F) q) ≤ act (bare g x b) F q := by
  simpa only [mul_one] using
    join_weight g D x b (fun _ => 1) (fun _ _ => le_rfl) hF q

/-- The marked time is taken only on the strict prefix. After
joining, every occurrence there still contributes to the full clock. -/
theorem join_timed_le (D : I → Prop) (x b a : I) (hF : Measurable F) (q : I → ℝ) :
    (∑ z, timed a (Cut.prefix g D x z) (act (bare g z b) F) q) ≤
      timed a (bare g x b) F q := by
  rw [timed_eq _ _ hF]
  refine le_trans ?_ (join_weight g D x b (fun w => (w.count a : ℝ≥0∞))
    ?_ (measurable_primitive a hF) q)
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [timed_eq _ _ (measurable_act _ hF),primitive_act _ _ hF]
    exact le_rfl
  · intro u v
    rw [List.count_append,Nat.cast_add]
    exact le_add_of_nonneg_right zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
