module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity

/-! # The operator represented by a local charge in all surrounding words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Tier.Ward (Velocity)
open Grading (Action)

def Adjoins (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (ρ : E → ι) (A : Action E) : Prop :=
  ∀ (v : Velocity) (x : E) {m : ℕ} (l : Fin m → ι) {y : Config 2 m},
    Function.Injective (withCenter y) → ∀ g : Point 2 → ℝ,
    ContDiff ℝ ∞ g → HasCompactSupport g → (g =ᶠ[𝓝 0] fun _ => 1) →
    (∀ i, g =ᶠ[𝓝 (y i)] fun _ => 0) →
      charge H τ (Fin.cons (ρ x) l) (withCenter y) v.field g =
        H (m+1) (Fin.cons (ρ (v.act A x)) l) (withCenter y)

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
