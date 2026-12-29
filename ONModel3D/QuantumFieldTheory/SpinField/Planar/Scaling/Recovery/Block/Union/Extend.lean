module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction

/-! Strong convergence of physical projections on the magnetic
information from a union and the open exterior of its closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Scaling Filter QFTInfra.Foundation
open Strong
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {I : Type} {A : ℕ → I → Set Site}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U V : Set (Point 2)}

/-- Extend the remote cylinder estimate through the interior and exterior
records, allowing an arbitrary mean-square approximation on the coupling. -/
theorem strong (hS : IsRawField S) (hp : ∀ n, Measurable (π n))
    (hl : ∀ n, ρ.map (π n) = ν.toMeasure) (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Mesh.field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hc : Block.Contains U a (fun n => ⋃ i, A n i))
    (hu : ∀ Y : Field 2 → ℝ, Cylinder (closure U)ᶜ Y → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Y ∘ Mesh.field S z (a n) |
        ⨆ i, Cell.information (A n i)]) (π n ξ) -
        (μ.toMeasure[Y | info U]) (G ξ))^2 ∂ρ) atTop (𝓝 0))
    {X : Field 2 → ℝ}
    (hm : ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧ X =ᵐ[μ.toMeasure] Y)
    (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν.toMeasure[Z n | ⨆ i, Cell.information (A n i)]) (π n ξ) -
      (μ.toMeasure[X | info U]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hf (n : ℕ) : Measurable (Mesh.field S z (a n)) := (lattice_scaled hS z (a n)).1
  have he (b : ℕ → Cut) (hb : Block.Generates U μ b) (j : ℕ) :
      ∀ᶠ n in atTop, Measurable[⨆ i, Cell.information (A n i)]
        (fun σ => read b j (Mesh.field S z (a n) σ)) := by
    filter_upwards [Block.Prediction.available hS z hb hc j] with n hn
    rw [Union.information]
    exact Cell.measurable_local ((Cell.measurable_read b j).comp (hf n))
      (Cell.depends_read b j hn)
  let s : Setting ρ :=
    ⟨ν,μ,U,fun n => Mesh.field S z (a n),π,G,fun n => ⨆ i, Cell.information (A n i),
      fun n => ⟨hp n,hl n⟩,⟨hG,hg⟩,fun n => Union.information_le (A n),hf,ht,he⟩
  exact Remote.project (s := s) (X := X) hu hm hX hZ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
