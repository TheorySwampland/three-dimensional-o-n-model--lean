module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Functional

/-! # One additional spin in the reflection space of a tower insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Realized (F : Realization P Δ B) (c : Fin 2) (φ : Section P.carrier V) : Prop where
  gram : ∀ (x y : P.carrier) {v w : Point 2}, Good v → Good w →
    ⟪φ.val x v,φ.val y w⟫_ℝ = radius w ^ (-2*Δ) *
      value F (fun _ : Fin 2 => c) x (F.symmetry.rotate (Tower.Motion.coord 2) y)
        ![point v,point (inversion w)]
  bound : ∀ {m : ℕ} (l : Fin m → Fin 2) (i : Fin m) (a : Fin m → Space) (x y : P.carrier),
    Function.Injective a → (∀ j, a j ≠ -basis 2) →
    (∀ j, j ≠ i → 1 < ‖a j‖) → l i = c →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in 𝓝 a, Motion.Admissible (basis 2) b → ‖b i‖ < 1 →
      |value F l x y b| ≤ C * ‖φ.val x (b i).ofLp‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
