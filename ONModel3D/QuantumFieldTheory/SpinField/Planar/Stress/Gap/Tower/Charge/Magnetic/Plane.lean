module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Core

/-! Plane-separated versions of the charge laws. Spectator labels may
be arbitrary, and the distinguished point remains on the side of
the test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Construction
open WardFlux.Single (Killing)

variable {ι : Type}

def PlaneZero (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {ρ : ℝ} {m : ℕ} (l : Fin m → ι) {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective y → (∀ i, y i 0 < ρ) →
    ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x ∈ tsupport g, ρ < x 0) → charge H τ l y V g = 0

def PlaneSlot (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (a : ι) (d : Factor ℝ) (C : Factor Tensor) : Prop :=
  ∀ {ρ : ℝ} {m : ℕ} (l : Fin m → ι) {p : Point 2} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective y → (∀ i, y i 0 < ρ) → ρ < p 0 →
    ContDiff ℝ ∞ V → Killing V → ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x ∈ tsupport g, ρ < x 0) → (g =ᶠ[𝓝 p] fun _ => 1) →
      charge H τ (Fin.cons a l) (Fin.cons p y) V g =
        response H τ a l p y V (d V p) (C V p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
