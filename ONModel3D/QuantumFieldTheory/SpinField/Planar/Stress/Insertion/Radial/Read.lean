module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The exterior magnetic word at radius ρ, expressed on the Hilbert
space of the unit sphere. The kernel of the inserted observable may be
different from the magnetic kernel used to construct the norm. -/

def radialVector (G : ScalarStressKernel 2 (Fin 2)) (Δ ρ : ℝ) (a : Word) : Space G Δ :=
  (ρ ^ (-(a.length:ℝ)*Δ) * a.scale Δ) • vector G Δ a

def SphereBound (G F : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) (c : Fixed.Part) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
    ∀ {ι : Type} [Fintype ι] (a : ι → Word) (u : ι → ℝ),
      |∑ j, u j * Fixed.Gap.target F c (a j).label (ρ • (a j).outer)| ≤
        C * ρ^(-p) * ‖∑ j, u j • radialVector G Δ ρ (a j)‖

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
