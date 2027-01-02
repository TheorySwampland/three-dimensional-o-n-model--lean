module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Error.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pin

/-! Project all later corrected rows before using the discrepancy on fixed words. The chosen word and the complete row agree on every live first site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite

open Finset MeasureTheory
open UniqueCFT.Report (Law splice)
open Recovery.Letter (Word)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m s N : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

open Translation.Reversal.Origin (difference pinError pin_decomposition)
open Precision.Chart (pull)
variable [Fintype B] [Nonempty B]
    (K : Rules B m) (ha : ∀ i ∈ A, ∃ z, i = Sum.inr z)
    (hi : Stationary.Interior A s) (h : box s ⊆ box N)

include hi in
theorem central_projection (f : (↥A → B) → ℝ) :
    central (s := N) K ha f = pull h (central (s := s) K ha f) := by
  funext x
  rw [central,pull,central]
  refine support K ha hi f ?_
  intro i hi'
  simp only [dite_eq_left (h hi'),dite_eq_left hi']

open Network Network.Flow
variable {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → ↥A → Law B} {q : Law (↥A → B)} {κ χ : ℝ}
    {F : Frame α} {a : ℕ} {u r H δ : ℝ} (C : Course F B m a u r H δ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box N) => E) ℝ)
    (G : ↥(box N) → B → E)

include hi h in
theorem pinned_difference (hd : (A : Set L.Index).Pairwise fun x y =>
      Disjoint (below L x) (below L y))
    (hq : Base μ Q q κ) (hχ : χ ≤ 1) {f : (↥A → B) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |difference C O G (central K ha f)| ≤
      ((κ⁻¹)^(box s).card * ∑ p, |pinError C O G s p|) * (q.mean f)^χ := by
  have hA : Fintype.card ↥A ≤ (box s).card := by simpa using interior_card ha hd hi
  rw [central_projection K ha hi h,pin_decomposition C O G h,mul_right_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (central_bounded K ha hf (floor_value hq hχ hf hA) p)
    (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite
end
