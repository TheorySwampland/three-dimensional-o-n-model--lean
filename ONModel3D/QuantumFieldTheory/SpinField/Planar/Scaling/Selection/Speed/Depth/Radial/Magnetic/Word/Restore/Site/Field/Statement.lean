module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Bump

/-! Uniform one-field conclusion. The intermediate budget and ratio bound
are chosen before any simultaneous annular estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Joining
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ]
    {F : Frame κ} {b : Book κ}
    {m g : ℕ} {ψ : RealTest} {p σ L lo hi ε : ℝ}

def RegularFamily (ψ : RealTest) (p σ L lo hi : ℝ) (m g : ℕ)
    (K : Channel (width m) (A × Tag.Bits)) (b : Book κ) (ε : ℝ) (F : Frame κ) : Prop :=
  ∃ M₀ ≥ (1:ℝ), ∃ C₀ ≥ (1:ℝ), ∀ B ≥ (1:ℝ),
    ∃ C ≥ (1:ℝ), ∃ M ≥ (0:ℝ), ∃ c > (0:ℝ), ∃ ρ ≥ (0:ℝ),
      ∀ {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
        {δ : ℝ} {G : Reference.Source},
        Spherical.Data μ k δ → Reference.Generates G μ → Critical.Interaction.UnitTwoPoint k δ →
        Spherical.Smooth k → Product.Markov μ → Meet.Restart.Tight W → 0 < δ → δ+σ ≤ p →
        (∃ a ∈ Set.Icc lo hi, Gap μ W δ ψ a p L) →
        (Budget μ W δ M₀ → ∀ ℓ > (0:ℝ), ℓ⁻¹ ≤ C₀ →
          Product.Subproducts μ W δ ℓ m g C₀ B) →
        Restore.Calibrated μ W k δ m g K b ε B C M c ρ F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
