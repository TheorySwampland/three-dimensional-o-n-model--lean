module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Peel

/-! Retain the first residual table of a pair when its second arm
is read. The vacuum factors cancel at the common intermediate table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E)

theorem step_raw (D : I → Prop) (x : I) (p : I → ℝ) (f : Flight I → Reading I) :
    Z g p * step g D x p f =
      ∑' e : Flight I, Cut.prefix g D x e.2 e.1 * integrate e.1 (Z g * f e) p := by
  rw [step_series,← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => by
    rw [move,mul_left_comm,ENNReal.mul_div_cancel (Z_pos g p).ne' (Z_top g p)]

theorem two_raw (D : I → Prop) (a : I × I) (p : I → ℝ)
    {F : I × I → (I → ℝ) → Reading I}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) :
    Z g p * two g D a p F =
      ∑' e : Flight I, ∑' d : Flight I,
        Cut.prefix g D a.1 e.2 e.1 * Cut.prefix g D a.2 d.2 d.1 *
          integrate e.1 (fun r => integrate d.1 (Z g * F (e.2,d.2) r) r) p := by
  rw [two,step_raw]
  refine tsum_congr fun e => ?_
  let K (d : Flight I) (r : I → ℝ) :=
    integrate d.1 (Z g * F (e.2,d.2) r) r
  have hm (d : Flight I) : Measurable (K d) :=
    measurable_integrate' _ (F := fun r => Z g * F (e.2,d.2) r)
      (((measurable_Z g).comp measurable_snd).mul (hF _)) measurable_id
  let f := fun r => step g D a.2 r fun d => F (e.2,d.2) r
  have he : Z g * f = fun r => ∑' d : Flight I, Cut.prefix g D a.2 d.2 d.1 * K d r :=
    funext fun r => step_raw g D a.2 r (fun d => F (e.2,d.2) r)
  rw [he,integrate_sum e.1 (f := fun d r => Cut.prefix g D a.2 d.2 d.1 * K d r)
    (fun d => (hm d).const_mul _),← ENNReal.tsum_mul_left]
  exact tsum_congr fun d => by rw [integrate_smul e.1 (hm d),← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
