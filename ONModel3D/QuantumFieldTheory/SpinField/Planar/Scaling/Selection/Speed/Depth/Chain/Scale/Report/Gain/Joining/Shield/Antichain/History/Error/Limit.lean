module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Error.Projection

/-! There are only finitely many prescribed words on the inner box. Their discrepancy gives one small error for every nonnegative joint test in every larger experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite

open Finset MeasureTheory
open UniqueCFT.Report (Law splice)
open Recovery.Letter (Word)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m s N : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

open Network Network.Flow Filter
open Translation.Reversal.Origin (difference pinError)
open StatisticalMechanics (eventually_subset_box)
open scoped Topology
variable [Fintype B] [Nonempty B]
    {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ χ y ε : ℝ} {F : Frame α} {a : ℕ} {u r H δ : ℝ} {R : ℕ → ℕ}
    (C : ℕ → Course F B m a u r H δ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : ↥(box (R j)) => E) ℝ)
    (G : ∀ j : ℕ, ↥(box (R j)) → B → E)

theorem relative_limit (hr : Tendsto R atTop atTop) (hy : 0 ≤ y) (hε : 0 < ε)
    (hχ : χ ≤ 1)
    (hp : ∀ p, Tendsto (fun j => pinError (C j) (O j) (G j) s p) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {L : Experiment.Layout m} {A : Finset L.Index}
      {Q : Ω → ↥A → Law B} {q : Law (↥A → B)}, Base μ Q q κ →
      ∀ ha : ∀ i ∈ A, ∃ z, i = Sum.inr z,
      (A : Set L.Index).Pairwise (fun x y => Disjoint (below L x) (below L y)) →
      Stationary.Interior A s → ∀ K : Rules B m,
      ∀ f : (↥A → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
        y * |difference (C j) (O j) (G j) (central K ha f)| ≤ ε * (q.mean f)^χ := by
  have h₀ : Tendsto (fun j =>
      y * ((κ⁻¹)^(box s).card * ∑ p, |pinError (C j) (O j) (G j) s p|)) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum univ (fun p _ => (hp p).abs)
    simpa only [abs_zero,sum_const_zero,mul_zero] using
      (ht.const_mul ((κ⁻¹)^(box s).card)).const_mul y
  filter_upwards [hr.eventually (eventually_subset_box (box s)),h₀.eventually_le_const hε]
    with j hj hj'
  intro L A Q q hq ha hd hi K f hf
  have h₁ := pinned_difference K ha hi hj (C j) (O j) (G j) hd hq hχ hf
  refine (mul_le_mul_of_nonneg_left h₁ hy).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj'
    (Real.rpow_nonneg (q.mean_nonneg fun x => (hf x).1) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite
end
