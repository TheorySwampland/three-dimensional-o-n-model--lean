module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group

/-! The properties of the magnetic multipliers used to compare coordinate charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Critical
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Footprint (J)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2}

/-- A local net with an abelian algebra of magnetic multipliers. Vacuum vectors
determine the restrictions, and exterior records glue over finite open covers. -/
structure Sector (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) : Prop where
  ambient : Light.Symmetry.Ambient Ω M
  vacuum : j (vacuum μ) = Ω
  abelian : D ≤ D.commutant
  restrict : ∀ {S : Set (Field 2)} {X : H →L[ℂ] H}, X ∈ D → Marks j S (X Ω) → Restricts j S X
  cover : ∀ {ι : Type} (s : Finset ι) (O : ι → Set ℂ) (E : Set ℂ), s.Nonempty →
    (∀ i ∈ s, IsOpen (O i)) → E ⊆ ⋃ i ∈ s, O i → J μ E ≤ ⨆ i ∈ s, J μ (O i)

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

/-- Two operators commuting with a common nonempty window agree when they mark
the same event. -/
theorem Sector.unique (h : Sector Ω M D j) {C : Set ℂ} (hC : IsOpen C) (hne : C.Nonempty)
    {X Y : H →L[ℂ] H} (hX : X ∈ (M C).commutant) (hY : Y ∈ (M C).commutant)
    {S T : Set (Field 2)} (hST : S =ᵐ[μ.toMeasure] T) (hS : Marks j S (X Ω)) (hT : Marks j T (Y Ω)) :
    X = Y :=
  eq_of_vacuum (h.ambient.cyclic C hC hne) hX hY ((hS.congr hST).eq hT)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
