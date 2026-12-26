module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Disintegrating the four axes leaves a product of two angular partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum)
open Moderate.Exchange (tableRatio tableGain)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E]

/-- The first squared radius at each site, with total squared radius d. -/
def x (d : V → ℝ) (q : V → I) (i : V) := d i * (q i).val

def base (u v : E → V) (J : E → ℝ) (d w : V → ℝ) : ℝ :=
  tableSum u v J w * tableSum u v J (d-w)

/-- The phase average of the real fourth harmonic in the two planes. -/
def four (x y : ℝ) : ℝ := x^2 + y^2 - 4*x*y

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
