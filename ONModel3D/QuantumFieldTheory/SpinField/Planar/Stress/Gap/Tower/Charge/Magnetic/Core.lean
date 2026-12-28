module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute

/-! Local charge identities for a distinguished first slot. Holding that
slot fixed makes the coefficients independent of the other positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

/-- The displacement, the value and an optional change of tensor label. -/
def response (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (a : ι) (l : Fin m → ι) (p : Point 2) (y : Config 2 m) (V : Point 2 → Point 2)
    (d : ℝ) (C : Tensor) : ℝ :=
  fderiv ℝ (H (m+1) (Fin.cons a l)) (Fin.cons p y) (Pi.single 0 (V p)) +
    d * H (m+1) (Fin.cons a l) (Fin.cons p y) +
    ∑ i, ∑ j, C i j / 2 * H (m+1) (Fin.cons (τ (i,j)) l) (Fin.cons p y)

abbrev Factor (E : Type) := (Point 2 → Point 2) → Point 2 → E

def mass (Δ : ℝ) : Factor ℝ := fun V p => Δ/3 * (∑ b, WardFlux.jac V p b b)

def spinMass : Factor ℝ := fun V p => ∑ b, WardFlux.jac V p b b

def frame (s : Fin 3 × Fin 3) : Factor Tensor :=
  fun V p => variation V p (Insertion.pair s)

def Slot (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (a : ι) (d : Factor ℝ) (C : Factor Tensor) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {p : Point 2} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective (Fin.cons p y) → ContDiff ℝ ∞ V → Killing V →
    ContDiff ℝ ∞ g → HasCompactSupport g → (g =ᶠ[𝓝 p] fun _ => 1) →
    (∀ j, g =ᶠ[𝓝 (y j)] fun _ => 0) →
      charge H τ (Fin.cons a l) (Fin.cons p y) V g =
        response H τ a l p y V (d V p) (C V p)

def PureSlot (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (σ : Fin 2 → ι) (a : ι) (d : Factor ℝ) (C : Factor Tensor) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {p : Point 2} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ},
    Function.Injective (Fin.cons p y) → ContDiff ℝ ∞ V → Killing V →
    ContDiff ℝ ∞ g → HasCompactSupport g → (g =ᶠ[𝓝 p] fun _ => 1) →
    (∀ j, g =ᶠ[𝓝 (y j)] fun _ => 0) →
      charge H τ (Fin.cons a (σ ∘ l)) (Fin.cons p y) V g =
        response H τ a (σ ∘ l) p y V (d V p) (C V p)

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
