module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The full Euclidean moment inequality includes repeated tests.
This controls a product of bounded functions with quadratic envelopes
by the covariance on the reference component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical NonGaussian.Pairing Finset MeasureTheory

variable {Q : FieldLaw 2} {M : MomentFamily 2} {k : ℕ} {F : Fin k → RealTest}

theorem square_word (hm : RepresentsMoments Q M) (hw : WordBound Q) (a : Fin 2)
    (hf : ∀ i x, 0 ≤ F i x) :
    Integrable (fun w : Field 2 => ∏ i, (w (componentTest a (F i)))^2) Q.toMeasure ∧
    (∫ w, ∏ i, (w (componentTest a (F i)))^2 ∂Q.toMeasure) ≤
      pairSum (fun i j => axisKernel Q F (copies k i) (copies k j)) univ := by
  let T := fun i => F (copies k i)
  have hi := (hm (k+k) (fun _ => a) T).1
  have he := (hw.comparison (fun _ => a) (f := T) (fun i => hf (copies k i))).2
  have hfun : (fun w : Field 2 => ∏ i, w (componentTest a (T i))) =
      (fun w => ∏ i, (w (componentTest a (F i)))^2) := by
    funext w
    rw [Fin.prod_univ_add]
    simp only [T,copies,Fin.append_left,Fin.append_right,id_eq,pow_two,prod_mul_distrib]
  rw [← hfun]
  refine ⟨hi,?_⟩
  refine he.trans_eq (pairSum_congr _ fun i _ j _ => ?_)
  exact ite_eq_left (by rfl)

theorem bounded_word (hm : RepresentsMoments Q M) (hw : WordBound Q) (a : Fin 2)
    (hf : ∀ i x, 0 ≤ F i x) {B : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hb : ∀ x, |B x| ≤ L*x^2) :
    (∫ w, ∏ i, |B (w (componentTest a (F i)))| ∂Q.toMeasure) ≤
      L^k * pairSum (fun i j => axisKernel Q F (copies k i) (copies k j)) univ := by
  obtain ⟨hi,he⟩ := square_word hm hw a hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hL _))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => prod_nonneg fun _ _ => abs_nonneg _)
    (hi.const_mul _) (.of_forall fun w => ?_)
  have h := prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (B (w (componentTest a (F i)))))
    (fun i _ => hb (w (componentTest a (F i))))
  simpa only [prod_mul_distrib,Fin.prod_const] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
