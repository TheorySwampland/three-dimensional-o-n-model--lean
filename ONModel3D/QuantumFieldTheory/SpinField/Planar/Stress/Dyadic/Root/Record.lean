module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-! Cell intensity and the two Palm descriptions of an update. An initial
root can be recorded by a report table. A marked point can instead record
all the old roots at a prescribed displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


variable {Ω I K Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [SFinite μ] {π : ProbabilityMeasure Ξ} {ρ : ℝ}

section Root

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {S : Ω → Finset I} {record : Ω × I → Ξ}

theorem Palm.mean_eq (h : Palm μ S ρ π record) {X : Ξ → Observable} {F : Ω → I → Observable}
    (hi : ∀ σ, Integrable (fun ξ => X ξ σ) π.toMeasure)
    (he : ∀ᵐ ω ∂μ, ∀ i ∈ S ω, F ω i = X (record (ω,i))) :
    (∀ σ, Integrable (fun ω => (∑ i ∈ S ω, F ω i) σ) μ) ∧
    mean μ (fun ω => ∑ i ∈ S ω, F ω i) = ρ • mean π.toMeasure X := by
  have ha (σ : SpinConfiguration 2) :
      (fun ω => (∑ i ∈ S ω, F ω i) σ) =ᵐ[μ] fun ω => ∑ i ∈ S ω, X (record (ω,i)) σ := by
    filter_upwards [he] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => congrFun (hω i hi) σ
  exact ⟨fun σ => (h.integral (hi σ)).1.congr (ha σ).symm, funext fun σ =>
    (integral_congr_ae (ha σ)).trans (h.integral (hi σ)).2⟩

theorem Palm.initial_raw {U : Update Ω I K} {ℓ M B : ℝ} {ν : Grid.Law}
    {J : Type} [Fintype J] (D : Ξ → Grid.Table J) (p : Part)
    (h : Palm μ (fun ω => U.roots ω 0) (B * ℓ⁻¹ ^ 3) π record)
    (hi : ∀ σ, Integrable (fun ξ => Grid.centered ν (Grid.root ν M p (D ξ)) σ) π.toMeasure)
    (he : ∀ᵐ ω ∂μ, ∀ i ∈ U.roots ω 0, U.read ω i ∅ =
      Grid.centered ν (Grid.root ν M p (D (record (ω,i))))) :
    (∀ σ, Integrable (fun ω => U.initial ω σ) μ) ∧
    mean μ U.initial = Grid.raw ν ℓ M B π D p :=
  h.mean_eq (X := fun ξ => Grid.centered ν (Grid.root ν M p (D ξ)))
    (F := fun ω i => U.read ω i ∅) hi he

end Root

section Mark

variable [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    {A : Stage Ω I K} {record : Ω × K → Ξ}

/-- On the marked Palm space the origin is the marked cell, while the
old roots in cell -u are still summed. -/
theorem Palm.values_eq {u : Site}
    (h : Palm μ (fun ω => A.marks ω 0) ρ π record)
    {X : Ξ → Observable}
    (hi : ∀ σ, Integrable (fun ξ => X ξ σ) π.toMeasure)
    (he : ∀ᵐ ω ∂μ, ∀ k ∈ A.marks ω 0,
      ∑ i ∈ A.roots ω (-u), A.change ω i k = X (record (ω,k))) :
    (∀ σ, Integrable (fun ω => A.incoming ω u σ) μ) ∧
    A.values μ u = ρ • mean π.toMeasure X :=
  h.mean_eq (F := fun ω k => ∑ i ∈ A.roots ω (-u), A.change ω i k) hi he

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
