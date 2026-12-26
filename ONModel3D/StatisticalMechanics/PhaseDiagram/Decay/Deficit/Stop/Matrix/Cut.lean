module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Increment

/-! Current blocks available before a step, independently of a future stopping rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

/-- One common positive matrix on the observed prefix, including the full cut
immediately before the next report. -/
theorem cut_before {k : ℕ} {ξ : Record K} {f : ℕ → Record K → Prop} {a δ : ℝ}
    (ha : 0 ≤ a) (h : P.inside f a δ k ξ) (hk : k < K) (I : Mark R) :
    ∃ M : Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
      M.PosSemidef ∧ (∀ j ≤ k, Below (P.current I ξ j) M) ∧ √(norm 4 M) ≤ (a+2) * I.size^(δ/2) := by
  have hc := (P.common_le_charge a I k ξ).trans
    (add_le_add ((h hk).1 I).le (allowance_le ha (δ/2) I))
  have hw := width_pos δ I
  obtain ⟨x,⟨M,hM,h₁,h₂⟩,h₃⟩ := exists_lt_of_csInf_lt (bounds_nonempty (P.current_pos I ξ) k)
    (lt_add_of_pos_right (common (P.current I ξ) k) hw)
  refine ⟨M,hM,h₁,h₂.trans (h₃.le.trans ?_)⟩
  unfold width at *
  linarith

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
