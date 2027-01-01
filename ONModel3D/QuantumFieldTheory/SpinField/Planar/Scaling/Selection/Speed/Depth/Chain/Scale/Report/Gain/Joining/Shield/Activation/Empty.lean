module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Terminal

/-! The empty seed restores the actual base distribution at order
zero. No scalar normalization or test probability is estimated at
that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

variable {D : Record F W η θ B X} {T : Record.Reading W} {δ b : ℝ}

namespace Record

open UniqueCFT.Report (Law)
open Pairing (Realized exponent)
open Acceleration.Support (Fiber Carrier)
open Real (exp)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Network.Diagram (Branch)
open UniqueCFT.Report (splice)

omit [IsProbabilityMeasure μ] in
theorem empty_value {y : ℝ} (hq : Base μ Q q δ)
    (hr : Realized F η c μ Q g 0 (fun _ : Fin 1 => empty) y) :
    y = q.mean g := by
  obtain ⟨J,z,L,K,U,X,hj,_,_,_,_,_,_,rfl⟩ := hr
  have he : J = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hj)
  have : IsEmpty (Branch (form (kinds empty))) := by
    rw [← Fintype.card_eq_zero_iff,Diagram.Forest.card_branch,endpoints_form]
    rfl
  rw [Precision.Forest.entry,← hq.table]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have ht (i : Fin 1) :
      Precision.Forest.reading F.protect F.ratio.val (Precision.Forest.picture empty)
        (X i) none = 1 :=
    prod_eq_one fun j _ => isEmptyElim j
  have hp : (∏ i, Precision.Forest.reading F.protect F.ratio.val
      (Precision.Forest.picture empty) (X i) none) = 1 := prod_eq_one fun i _ => ht i
  simp only [hp,Pi.one_apply,mul_one,he]
  exact congrArg _ (funext fun v => congrArg g (funext fun i => by simp [splice]))

def vacuum (θ : Wide) (w : W) := exp θ.val • N.dirac w

theorem vacuum_mem {w : W} (hw : D.used w = 0) :
    vacuum θ w ∈ grade D.used 0 := by
  intro f hf
  rw [vacuum,map_smul,_root_.smul_apply,N.eval_dirac,hf w hw.le,smul_zero]

theorem vacuum_bound (θ : Wide) (w : W) : ‖vacuum θ w‖ ≤ exp θ.val := by
  rw [vacuum,norm_smul_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (N.norm_dirac_le _)

omit [IsProbabilityMeasure μ] in
theorem Test.origin (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty) :
    N.eval W (vacuum θ w) (T θ 0) = q.mean g := by
  have hr := h.entry w
  rw [hw,h.scaled.scale η θ le_rfl D.room.le le_rfl,he,price_empty] at hr
  rw [vacuum,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact empty_value hq hr

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
