module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Family

/-! First moment for products of diagrams registered at different
scales. The only disjointness across diagrams concerns root balls.
In particular, the joint law need not split across diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Layout Volume.Space Ω}
    {A B L C K ρ ε η : ℝ} {S : Finset ι} {w : ι → Flow.Family} {D : ι → ℝ}
    {X : ∀ i, Diagram.Branch (Flow.form (Flow.kinds (w i))) → Ω → ℝ}

theorem many (h : Control A B L C K ρ ε) (hη : 0 ≤ η)
    (hl : Second μ P.leg) (hg : Second μ P.gap)
    (hr : ∀ i ∈ S, Registered A B L (D i) (w i))
    (hd : (S : Set ι).PairwiseDisjoint (fun i => region A B L (picture (w i)) none))
    (ht : ∀ i ∈ S, Tree P μ A B L C K ρ ε (picture (w i)) (X i)) :
    value μ (∏ i ∈ S, reading A B (picture (w i)) (X i) none) ≤
      ∏ i ∈ S, scaleWeight C ρ η ε (D i) (w i) :=
  (Bound.prod (fun i hi => (ht i hi).registered h hη (hr i hi)) hd).integral hl hg

theorem test_many (h : Control A B L C K ρ ε) (hη : 0 ≤ η)
    (hl : Second μ P.leg) (hg : Second μ P.gap)
    (hr : ∀ i ∈ S, Registered A B L (D i) (w i))
    (hd : (S : Set ι).PairwiseDisjoint (fun i => region A B L (picture (w i)) none))
    (ht : ∀ i ∈ S, Tree P μ A B L C K ρ ε (picture (w i)) (X i))
    (hi : Integrable (∏ i ∈ S, reading A B (picture (w i)) (X i) none) μ)
    {Y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂μ, |Y ω| ≤ (∏ i ∈ S, reading A B (picture (w i)) (X i) none) ω) :
    |value μ Y| ≤ ∏ i ∈ S, scaleWeight C ρ η ε (D i) (w i) := by
  rw [value,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (by simpa only [Real.norm_eq_abs] using hy)).trans
    (many h hη hl hg hr hd ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
