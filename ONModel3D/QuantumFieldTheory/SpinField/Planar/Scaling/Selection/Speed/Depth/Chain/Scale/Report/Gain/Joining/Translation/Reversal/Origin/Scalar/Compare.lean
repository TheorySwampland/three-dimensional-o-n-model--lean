module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar.Channel
import Mathlib.Tactic.Ring

/-! The difference between the normalized board and the lifted child estimate is separate from the actual positive tilt. The formula keeps both denominators unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar

open Finset Filter Reference MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Network Network.Flow
open Joining.Precision (response)
open Joining.Precision.Chart (valuation represents exposed)
open Translation.Interior.Pin (estimate)
open Normalize (total)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m M N : ℕ}
    (K : Word B m → Law B) (p : Word B M)

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame κ} {u r H δ t : ℝ} {n : ℕ}

set_option maxHeartbeats 1200000

variable (T : Tilt (Word B m)) (S : ℂ → Finset Site → ℂ)
    (R : Word (Word B m) M → ℂ → Finset Site → ℂ)
    (C : Course F B m n u r H δ)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (U : ↥(box N) → Word B m → E)
    (G : ↥(box N) → B → E)

def residual (t : ℝ) : ℝ :=
  (estimate T S R (response K id (test p)) t).re -
    (if h : box M ⊆ box N then C.source (box N) (pin h p) else 0) /
      C.source (box N) (fun _ => 1)

theorem parent (h : box M ⊆ box N) (hp : Positive T t)
    (hr : represents O K U (fun i => Joining.Precision.Chart.price T t i.val) G)
    (hu : ∀ x, O (fun i => U i (x i)) = exposed T t (box N) x) :
    valuation O G (pin h p) / valuation O G (fun _ => 1) =
      (T.mean ∅ (response K id (test p)) t).re :=
  (Joining.Precision.Circuit.Cylinder.ratio K O U G hp hr hu h (test p)).symm

theorem compare (h : box M ⊆ box N) (hv : box M ⊆ T.zone)
    (hp : Positive T t)
    (hr : represents O K U (fun i => Joining.Precision.Chart.price T t i.val) G)
    (hu : ∀ x, O (fun i => U i (x i)) = exposed T t (box N) x) :
    pinError C O G M p =
      (∑ q, conditional K p q * (Translation.Interior.Pin.gap T S R q t).re) + residual (N := N) K p T S R C t := by
  have he := congrArg Complex.re (channel K p T S R hv t)
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  rw [pinError,dite_eq_left h,difference,parent K p T O U G h hp hr hu,
    residual,dite_eq_left h,← he]
  ring

omit [MeasurableSingletonClass B] in
theorem residual_eq (h : box M ⊆ box N)
    (h₀ : total T.zone S t = (C.source (box N) (fun _ => 1) : ℂ))
    (h₁ : ∑ q, (conditional K p q : ℂ) * Monomial.touch T (box M) q t *
      total T.zone (R q) t = (C.source (box N) (pin h p) : ℂ)) :
    residual (N := N) K p T S R C t = 0 := by
  rw [residual,dite_eq_left h,expanded,h₁,h₀,← Complex.ofReal_div,Complex.ofReal_re,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Scalar
end
