module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! Couple a weak limit of the magnetic field with samples of the
original spin state. The same coupling works for every test window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open Critical Scaling Filter MeasureTheory
open Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {μ : FieldLaw 2}

theorem exists_coupling (hS : IsRawField S)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) :
    ∃ ρ : Measure Space, IsProbabilityMeasure ρ ∧
      ∃ (π : ℕ → Space → Ω) (G : Space → Field 2),
        (∀ n, Measurable (π n)) ∧ (∀ n, ρ.map (π n) = ν.toMeasure) ∧
        Measurable G ∧ ρ.map G = μ.toMeasure ∧
        ∀ f : SpinTest 2, TendstoInMeasure ρ
          (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f) := by
  obtain ⟨b,hb⟩ := Block.generates Set.univ μ
  obtain ⟨ρ,hρ,hg,hl,hr⟩ := realization hS h hb
  exact ⟨ρ,hρ,sample,Prod.fst,measurable_sample,hl,measurable_fst,hg,
    convergence hS h hb measurable_sample hl measurable_fst hg hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
