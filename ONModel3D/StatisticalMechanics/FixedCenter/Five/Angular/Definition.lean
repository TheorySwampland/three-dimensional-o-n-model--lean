module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Network
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Arrow

/-! Conserved directed arrows on the angular graph, centerstep/slope.md and
centerstep/transfer.md. The variables of the generating series are the
squared radii. In particular the differentiated series makes sense at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset PhaseDiagram
open Moderate.Exchange (tableRatio tableGain tableLog)
open Moderate.Coupling (tableSum)
open XY.Current (Arrow sector)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Partition function with imaginary shifts. -/
def Z (u v : E → V) (J t : E → ℝ) (w : V → ℝ) : ℝ :=
  tableSum u v J w * tableRatio u v J t w

def F (u v : E → V) (J t : E → ℝ) (w : V → ℝ) : ℝ := Real.log (Z u v J t w)

abbrev Flow (E : Type) := E × Bool → ℕ

/-- End of an arrow, with the positive Fourier character at its end. -/
def tip (u v : E → V) (a : Arrow E) : V := if a.2 then u a.1 else v a.1

def character (u v : E → V) (a : Arrow E) : XY.Charge V :=
  XY.evaluation (tip u v a) / XY.evaluation (tip v u a)

def bias (t : E → ℝ) (a : Arrow E) : ℝ := if a.2 then -t a.1 else t a.1

def rate (J t : E → ℝ) (a : Arrow E) : ℝ := J a.1 / 2 * Real.exp (bias t a)

/-- Total multiplicity of incoming arrows at a vertex. -/
def count (u v : E → V) (m : Flow E) (i : V) : ℕ :=
  ∑ a : Arrow E with tip u v a = i, m a

/-- The weight at unit radii, zero unless all charges balance. -/
def atom (u v : E → V) (J t : E → ℝ) (m : Flow E) : ℝ :=
  sector (character u v) (rate J t) 1 m

def term (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (m : Flow E) : ℝ :=
  atom u v J t m * ∏ i, w i ^ count u v m i

/-- The monomial with the factor at the specified vertex left out. -/
def rest (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (m : Flow E) : ℝ :=
  atom u v J t m * ∏ j ∈ univ.erase i, w j ^ count u v m j

/-- The unnormalized coefficient of the single-site expansion. -/
def coeff (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (n : ℕ) : ℝ :=
  ∑' m : ↥((fun m => count u v m i) ⁻¹' {n}), rest u v J t w i m.val

def diff (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (m : Flow E) : ℝ :=
  rest u v J t w i m * count u v m i * w i ^ (count u v m i - 1)

/-- Logarithmic slope in the original squared-radius variable. -/
def slope (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  (∑' m, diff u v J t w i m) / Z u v J t w

def visits (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  w i * slope u v J t w i

/-- Expected visits from multiplicities strictly above the cutoff. -/
def tail (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (K : ℝ) : ℝ :=
  (∑' n : ℕ, if K < n then coeff u v J t w i n * w i ^ n * n else 0) / Z u v J t w

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
