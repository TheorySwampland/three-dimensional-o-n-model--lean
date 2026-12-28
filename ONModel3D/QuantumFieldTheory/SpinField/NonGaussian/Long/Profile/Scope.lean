module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Quiet
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer

/-! Hypotheses on a specified family of outer scales. Finite shifts and
box multipliers are fixed before taking the limit through that family.
In particular the grid estimates need not hold at unrelated records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile

open Filter MeasureTheory Threshold Qualification
open Critical (Spacing)
open scoped Topology

structure Scope (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (P : ℕ → Prop) : Prop where
  selected : ∀ n, P n → Selected ν η n
  bounds : ∃ ρ C : ℝ, 5/2-η < ρ ∧ ρ < 3 ∧ 0 < C ∧
    ∀ k : ℕ, ∀ᶠ v : ℕ in atTop, P v → ∀ j ≤ k, Bounds ν ρ (gain η) C v j
  regular : ∃ p : ℝ, 0 ≤ p ∧ p < 3 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, P v →
    Charge.Regular (amplitude ν) (-p) C (2^v)
  quiet : Quiet ν P

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {P : ℕ → Prop}
    {F : Spacing → SpinConfiguration 2 → Field 2}

theorem Scope.of_vanishing (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) :
    Scope ν η (Selected ν η) := by
  obtain ⟨Q,hQ⟩ := Bridge.Arm.exists_visit
  refine ⟨fun _ h => h,Long.Profile.bounds hν hF hW hη hη',?_,Quiet.of_vanishing hν hF hW _⟩
  refine ⟨11/4,by norm_num,by norm_num,?_⟩
  exact (Qualification.free hν hQ (ρ := 11/4) (by norm_num) (by norm_num)).2
    (arm_steps hν hQ hF hW) (1+η) (by positivity) (by linarith)

theorem Scope.control (h : Scope ν η P) (hν : IsFreeBoundaryState betaChi ν)
    (hη' : η < 1/8) : ∃ C : ℝ, 0 < C ∧ Harmonic.Scale.Restricted ν η C P := by
  obtain ⟨ρ,C,_,_,hC,hb⟩ := h.bounds
  exact Harmonic.Scale.restricted hν hη' hC hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile
end
