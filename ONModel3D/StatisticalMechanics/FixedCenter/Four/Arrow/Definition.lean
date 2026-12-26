module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Exponential

/-! Unit-radius arrow statistics of a finite angular graph. The entire
edge strength is included in J. Positive orientation is the character
at u divided by that at v, with bias exp(-t), as in Five.Angular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

abbrev total (m : Flow E) (e : E) : ℕ := XY.Current.count m e

def net (m : Flow E) (e : E) : ℤ := (m (e,true) : ℤ) - m (e,false)

abbrev law (u v : E → V) (J t : E → ℝ) := mass u v J t 1

def avg (u v : E → V) (J t : E → ℝ) (f : Flow E → ℝ) : ℝ :=
  ∑' m, law u v J t m * f m

def mean (u v : E → V) (J t : E → ℝ) (e : E) : ℝ :=
  avg u v J t (fun m => total m e)

def slope (u v : E → V) (J t : E → ℝ) (e : E) : ℝ :=
  mean u v J t e - mean u v J 0 e

def scale (J r : E → ℝ) (x : ℝ) (e : E) : ℝ := J e * Real.exp (x * r e)

def load (r : E → ℝ) (m : Flow E) : ℝ := ∑ e, (total m e : ℝ) * r e

def cov (u v : E → V) (J t : E → ℝ) (f g : Flow E → ℝ) : ℝ :=
  avg u v J t (fun m => f m * g m) - avg u v J t f * avg u v J t g

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
