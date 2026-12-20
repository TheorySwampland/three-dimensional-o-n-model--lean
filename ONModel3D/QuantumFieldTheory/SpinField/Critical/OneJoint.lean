module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.IsingInput
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.IsingLimit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
import ONModel3D.StatisticalMechanics.Ising.Critical

/-! A single one-component law and one fixed normalization for all mesh
subsequences. Ising I supplies the positive reflected pairing in those units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open StatisticalMechanics.Ising
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectTest)

theorem reflection {ν : ProbabilityMeasure (SpinConfiguration 1)}
    (hg : IsGibbsState (criticalBeta 1) ν) :
    HasCubicSymmetry ν ∧ HasTimeReflection ν := by
  obtain ⟨ρ,_,hρ,_,_,hc,hr⟩ := exists_reflection_state 1
  have he : ρ = ν := critical_gibbs_unique hρ hg
  exact he ▸ And.intro hc hr

/-- No lattice input is assumed. On the second mesh the positive
reflection form is witnessed strictly away from the time-zero plane. -/
theorem exists_joint_subseq :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 1)) (hp : HasPositiveSpinMoments ν)
      (F : Spacing → SpinConfiguration 1 → Field 1),
      IsCriticalSpinState ν ∧ HasComponentPressure ν ∧ HasCubicSymmetry ν ∧
      HasTimeReflection ν ∧ IsLatticeField (varianceUnit ν hp.twoPoint_nonneg) F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 1) (M : MomentFamily 1),
          StrictMono k ∧ Vanishing (a ∘ k) ∧
          HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
          RepresentsMoments μ M ∧ JointConvergence ν (a ∘ k) M jointFilter ∧
          JointReflectionPositive M ∧
          (∀ f : SpinTest 1, (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
          (1 ≤ ∫ ω, (ω (componentTest 0 plateau))^2 ∂μ.toMeasure) ∧
          μ.toMeasure ≠ Measure.dirac 0) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw 1) (M : MomentFamily 1),
        Vanishing a ∧ HasFieldLimit atTop (fun j => ν.map (F (a j))) μ ∧
        RepresentsMoments μ M ∧ JointConvergence ν a M jointFilter ∧
        JointReflectionPositive M ∧
        ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
          tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
          ∀ i : Fin (1 : ℕ+), 0 < ∫ ω, ω (componentTest i (reflectTest f)) *
            ω (componentTest i f) ∂μ.toMeasure := by
  obtain ⟨ν,hν,hf,hp,he⟩ := exists_state
  obtain ⟨hc,hr⟩ := reflection hν.gibbs
  have hF := isLatticeField (N := 1) (varianceUnit ν hp.twoPoint_nonneg)
  have hall := Critical.exists_joint_subseq hν hp he hc hr hF
  refine ⟨ν,hp,_,hν,he,hc,hr,hF,fun a ha => ?_,?_⟩
  · obtain ⟨k,μ,M,hk,hak,hl,hm,hj,hpos,hcen,hpl,hne⟩ := hall a ha
    exact ⟨k,μ,M,hk,hak,hl,hm,hj,hpos,hcen,by simpa using hpl 0,hne⟩
  · let a : ℕ → Spacing := fun j => reciprocal (j + 1) (Nat.succ_pos _)
    have ha : Vanishing a := vanishing_reciprocal (r := Nat.succ)
      (strictMono_id.add_const 1) (fun j => Nat.succ_pos j)
    obtain ⟨k,μ,M,_,hak,hl,hm,hj,hpos,_,_,hne⟩ := hall a ha
    exact ⟨a ∘ k,μ,M,hak,hl,hm,hj,hpos,reflected_of_scalar hf hF hak hl.1 hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
end
