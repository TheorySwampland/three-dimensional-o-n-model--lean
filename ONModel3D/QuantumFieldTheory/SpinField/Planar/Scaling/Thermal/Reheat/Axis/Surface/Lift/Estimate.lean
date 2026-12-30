module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Square moments of the central insertions dominate the sandwich
pairing. The two end words contribute a fixed constant independent of
the number of insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open NonGaussian.Charge.Truncation (abs_clip continuous_clip)
open Selection.Letter.Packet.Field.Annulus (measurable_move)
open Selection.Letter.Packet.Field.Plane (zeroRecord_le)

private theorem cut_bound (T : Probe.Traces hm) (b : Cut) (w : Field 2) :
    |(T.observation b.letter b.pos).value w| ≤ b.c :=
  abs_clip b.pos.le _

private theorem ends_bound (T : Probe.Traces hm) (l : Steps) :
    ∃ K ≥ (0:ℝ), (∀ t w, |observe T l t w| ≤ K) ∧ ∀ t w, |observeNeg T l t w| ≤ K := by
  induction l with
  | nil => exact ⟨1,zero_le_one,by simp [observe],by simp [observeNeg]⟩
  | cons z l ih =>
    obtain ⟨s,b⟩ := z
    obtain ⟨K,hK,he,hf⟩ := ih
    refine ⟨b.c*K,mul_nonneg b.pos.le hK,fun t w => ?_,fun t w => ?_⟩
    · rw [observe,abs_mul]
      exact mul_le_mul (cut_bound T b _) (he _ _) (abs_nonneg _) b.pos.le
    · rw [observeNeg,abs_mul]
      exact mul_le_mul (cut_bound T b _) (hf _ _) (abs_nonneg _) b.pos.le

private theorem square_integrable (T : Probe.Traces hm) (b : Cut) (s : ℝ) (n : ℕ) :
    Integrable (fun w => (middle T b s n w)^2) Q.toMeasure := by
  have hc : Measurable (T.observation b.letter b.pos).value :=
    ((continuous_clip b.c).measurable.comp
      (T.measurable b.letter.color b.letter.level b.letter.point.2)).mono zeroRecord_le le_rfl
  have hd : Measurable (middle T b s n) :=
    Finset.measurable_prod _ fun _ _ => hc.comp (measurable_move _)
  refine (integrable_const ((b.c^n)^2)).mono' (hd.pow_const 2).aestronglyMeasurable ?_
  refine .of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (sq_le_sq.mpr ?_)
  rw [abs_of_nonneg (pow_nonneg b.pos.le _),middle,Finset.abs_prod]
  have hb := Finset.prod_le_prod₀ (s := Finset.range n) (fun _ _ => abs_nonneg _)
    (fun j _ => cut_bound T b (move (Pi.single 0 (s + 2*s*(j:ℝ))) w))
  simpa only [Finset.prod_const,Finset.card_range] using hb

theorem Wick.powers {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) (b : Cut) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hb : ∀ n, (∫ w, (middle T b s n w)^2 ∂Q.toMeasure) ≤ R^n)
    {l : Steps} (hl : Positive l) :
    ∃ K ≥ (0:ℝ), ∀ n : ℕ,
    (⟪act C B l Ω,(Probe.damp C s (B b) ^ n) (act C B l Ω)⟫_ℂ).re ≤ K * (1+R)^n := by
  obtain ⟨K,hK,he,hf⟩ := ends_bound T l
  refine ⟨K^2*2,mul_nonneg (sq_nonneg _) zero_le_two,fun n => ?_⟩
  rw [Wick.power_pair hS hQ h b hs n hl,Complex.ofReal_re]
  let Y := fun w => observeNeg T l 0 w * (middle T b s n w * observe T l (2*s*(n:ℝ)) w)
  calc
    _ ≤ ‖∫ w, Y w ∂Q.toMeasure‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∫ w, K^2 * (1 + (middle T b s n w)^2) ∂Q.toMeasure := by
      have hi := (integrable_const (1:ℝ)).add (square_integrable T b s n)
      refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun w => ?_)
      dsimp only [Y]
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      have hmid : |middle T b s n w| ≤ 1 + (middle T b s n w)^2 := by
        nlinarith only [sq_nonneg (|middle T b s n w|-1), sq_abs (middle T b s n w),
          sq_nonneg (middle T b s n w)]
      refine (mul_le_mul (hf _ _) (mul_le_mul hmid (he _ _) (abs_nonneg _)
        (add_nonneg zero_le_one (sq_nonneg _))) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK).trans_eq ?_
      ring
    _ ≤ K^2*2*(1+R)^n := by
      rw [integral_const_mul,integral_add (integrable_const _) (square_integrable T b s n),
        integral_const,probReal_univ,one_smul,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [two_mul]
      exact add_le_add (one_le_pow₀ (le_add_of_nonneg_right hR)) ((hb n).trans
        (pow_le_pow_left₀ hR (le_add_of_nonneg_left zero_le_one) n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
