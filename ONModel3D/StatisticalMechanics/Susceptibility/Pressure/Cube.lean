module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition

/-! Cubic auxiliary field used in the chessboard estimate, before the two pressure limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

/-- The joint partition on a cubic torus, read after the imaginary shift. -/
def cubePartition (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) : ℝ :=
  (∫ σ, Complex.exp (twist Prod.fst (FixedCenter.Large.target (dyadicProjection k))
       (fun _ => β) i j (fun e => t * uniform e) σ) *
      (Real.exp (Stiffness.Slab.act i Prod.fst (FixedCenter.Large.target (dyadicProjection k))
        (fun _ => β) (fun _ => h) σ) : ℂ) ∂LeeYang.prior (DyadicTorus k) N).re

def cubeGain (β : ℝ) (i j : Fin N) (h t : ℝ) (k : ℕ) : ℝ :=
  Real.log (cubePartition β i j h t k / cubePartition β i j 0 0 k) /
    Fintype.card (DyadicTorus k)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
