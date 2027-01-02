module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Bundle

/-! Sum over the alternative lists only after each simultaneous choice has been paid. Lists in different shells can belong to different meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Function
open Frontier (Bounded reading moment alarm bounded_alarm bounded_reading alarm_mul total)
open Precision.Portion (Moment)
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {b δ : ℝ}

variable [IsProbabilityMeasure μ] {B : I → Bundle Ω} {s : Finset I}

theorem Test.bound (hd : 0 ≤ δ) (hδ : ∀ i, total (B i).lists (B i).q ≤ δ)
    (h : Test μ B s W b) (hw : Bounded W) (hb : 0 ≤ b) :
    (∫ x, W x * reading s (fun i => (B i).score) x ∂μ) ≤ b * δ^s.card := by
  induction s using Finset.induction_on generalizing W b with
  | empty =>
    have h₀ := h (fun _ => ∅) (by simp)
    simpa only [picked,reading,prod_empty,mul_one,card_empty,pow_zero] using h₀
  | @insert i s hi ih =>
    let g := reading s (fun i => (B i).score)
    have hg : Bounded g := bounded_reading fun i _ => (B i).unit
    have hh := alarm_mul (μ := μ) (B i).bounded (B i).lists (hw.mul hg)
    let u (J : Finset (B i).T) (x : Ω) := (B i).read J x * W x
    have ha (J : Finset (B i).T) (hJ : J ∈ (B i).lists) :
        (∫ x, u J x * g x ∂μ) ≤ ((B i).price J * b) * δ^s.card :=
      ih (h.step hi J hJ) (((B i).range J).mul hw)
        (mul_nonneg (pow_nonneg (B i).gain _) hb)
    calc
      _ = ∫ x, alarm (B i).lists (B i).hit x * (W x * g x) ∂μ := by
        apply integral_congr_ae
        refine .of_forall fun x => ?_
        dsimp only
        rw [Frontier.reading_insert hi]
        exact mul_left_comm _ _ _
      _ ≤ _ := hh
      _ ≤ ∑ J ∈ (B i).lists, (B i).price J * (b * δ^s.card) := by
        refine sum_le_sum fun J hJ => ?_
        simpa only [u,Bundle.read,mul_assoc] using ha J hJ
      _ ≤ b * δ^(insert i s).card := by
        rw [← sum_mul,card_insert_of_notMem hi,pow_succ']
        exact (mul_le_mul_of_nonneg_right (hδ i)
          (mul_nonneg hb (pow_nonneg hd _))).trans_eq (mul_left_comm _ _ _)

theorem simultaneous (hd : 0 ≤ δ) (hδ : ∀ i, total (B i).lists (B i).q ≤ δ)
    (h : ∀ s, Test μ B s (fun _ => 1) 1) :
    Moment μ (fun i => (B i).score) δ := by
  intro s
  have hw : Bounded (fun _ : Ω => (1:ℝ)) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  simpa only [Precision.Forest.value,Finset.prod_apply,reading,one_mul] using
    (h s).bound hd hδ hw zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
