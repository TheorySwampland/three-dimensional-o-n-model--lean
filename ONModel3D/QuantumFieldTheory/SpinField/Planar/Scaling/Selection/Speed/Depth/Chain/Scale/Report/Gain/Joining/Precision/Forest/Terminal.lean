module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer

/-! A terminal signed superposition has absolute cost at most its
weighted total variation. The registered scales and the activated
letters may both vary with the coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter

variable {Ω ι I Z Y : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    [MeasurableSpace Y] {μ : Measure Ω} {A B L C K ρ ε η : ℝ}

theorem terminal {T : Type} {R : Register T} {M n : ℕ} {v : ℕ → ℝ} {F : ℝ}
    (h : Control A B L C K ρ ε) (hη : 0 ≤ η)
    (P : Y → Layout Volume.Space Ω) (S : Y → Finset ι)
    (w : Y → ι → Flow.Family) (D : Y → ι → ℝ)
    (X : ∀ y i, Branch (Flow.form (Flow.kinds (w y i))) → Ω → ℝ)
    (Q : Ω → I → Law Z) (J : Y → Finset I) (z : Y → I → Z)
    {g : (I → Z) → ℝ} (hf : ∀ u, |g u| ≤ 1)
    (hl : ∀ y, Second μ (P y).leg) (hg : ∀ y, Second μ (P y).gap)
    (hr : ∀ y, ∀ i ∈ S y, Registered A B L (D y i) (w y i))
    (hd : ∀ y, (S y : Set ι).PairwiseDisjoint (fun i => region A B L (picture (w y i)) none))
    (ht : ∀ y, ∀ i ∈ S y, Tree (P y) μ A B L C K ρ ε (picture (w y i)) (absolute (X y i)))
    (hi : ∀ y, Integrable (∏ i ∈ S y,
      reading A B (picture (w y i)) (absolute (X y i)) none) μ)
    (ν : Measure Y) (a : Y → ℝ)
    (hw : Integrable (fun y => |a y| * ∏ i ∈ S y, scaleWeight C ρ η ε (D y i) (w y i)) ν)
    (hc : (∫ y, |a y| * ∏ i ∈ S y, scaleWeight C ρ η ε (D y i) (w y i) ∂ν) ≤ F)
    {x : ℝ} (he : x = ∫ y, a y * entry μ A B (S y) (w y) (X y) Q (J y) (z y) g ∂ν) :
    Layer F M n v n R x x := by
  apply Layer.done
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hw (.of_forall fun y => ?_)).trans hc
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_le h hη (hl y) (hg y) (hr y) (hd y) (ht y)
    (hi y) Q (J y) (z y) hf) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
