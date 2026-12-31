module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Step
import Mathlib.Tactic.Positivity

/-! Reconnect the annular traversal to a marked step. The only
charge to the surrounding graph is the cost of the cut and the
single-ball estimate, while the continuing branch keeps the
actual normalized product of mismatches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} {P : Layout α Ω} {U V W : Set α}
    {F A T : Ω → ℝ} {a κ θ : ℝ} {X : ι → Ω → ℝ} {S : Finset ι} {level : ι → ℕ}

theorem branch (hx : ∀ i, UnitTest (X i)) (hk : 0 < κ) (hθ : 0 < θ)
    (hf : P.test U F) (ha : Bound P μ U A a) (ht : 0 ≤ value μ T)
    (hz : P.gap W (token X θ S)) (hd : Disjoint W V) (hw : W ∪ V ⊆ U)
    (h : ∀ {D H}, Disjoint U D → P.test D H → Integrable H μ ∧ 0 ≤ᵐ[μ] H ∧
      value μ (H*F) ≤ value μ (H*A) + value μ (H*T) ∧ Walk μ X level S κ H T) :
    Step P μ U V F T (a + (S.card:ℝ)*κ⁻¹*value μ T) (θ^S.card) := by
  refine step_of_cut hf (.single (Or.inr hz)) hd hw ha (by positivity) (by positivity) ?_
  intro D H hs hh
  obtain ⟨hi,hn,he,hr⟩ := h hs hh
  have hc := hr.cost hx hk hi hn ht
  rw [settled hθ] at hc
  rw [add_assoc]
  exact he.trans (add_le_add le_rfl hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
