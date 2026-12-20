module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! The one-component conclusion in the exact spin-field interfaces.
The same state and normalization are used for every requested mesh
and for the distinguished nonzero sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom

theorem exists_nonzero_qft_limit_one :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 1)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration 1 → Field 1),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 1) (S : MomentFamily 1)
          (W : JointDistribution 2 (Fin (1 : ℕ+))),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw 1) (S : MomentFamily 1)
        (W : JointDistribution 2 (Fin (1 : ℕ+))),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W := by
  obtain ⟨ν,z,F,hν,hF,h⟩ := Scalar.arbitrary_mesh
  refine ⟨ν,z,F,hν,hF,fun a ha => ?_,?_⟩
  · obtain ⟨k,μ,S,W,hk,hW,_⟩ := h a ha
    exact ⟨k,μ,S,W,hk,hW⟩
  · have ha := vanishing_reciprocal (r := Nat.succ) (strictMono_id.add_const 1)
      (fun j => Nat.succ_pos j)
    obtain ⟨k,μ,S,W,_,hW⟩ := h _ ha
    exact ⟨_,μ,S,W,hW⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
