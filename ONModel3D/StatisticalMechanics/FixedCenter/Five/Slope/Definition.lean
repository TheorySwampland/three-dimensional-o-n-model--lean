module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Law

/-! One-dimensional conditional laws on the unit share, centerstep/slope.md (4)–(5).
The ordinary and shifted fields are functions of squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory
open Split (plus)

variable {V E : Type} [DecidableEq V]

/-- Restore the coordinate at site i from its share of the four-axis total. -/
def line (d w : V → ℝ) (i : V) (r : ℝ) : V → ℝ := Function.update w i (d i * r)

def normal (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) 1, f (line d w i r)

/-- Conditional density of the share with the other coordinates fixed. -/
def density (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) (r : ℝ) : ℝ :=
  f (line d w i r) / normal d f w i

/-- The conditional mean share, before multiplication by the total squared radius. -/
def mean (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) 1, r * density d f w i r

/-- Conditional expectation of a test on the full table. -/
def look (d : V → ℝ) (f : (V → ℝ) → ℝ) (w : V → ℝ) (i : V) (φ : (V → ℝ) → ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) 1, φ (line d w i r) * density d f w i r

variable [Fintype V] [Fintype E]

/-- The shift's contribution to the logarithmic slope. -/
def gain (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) : ℝ :=
  Angular.slope u v J t w i - Angular.slope u v J 0 w i

/-- The retained positive part after truncating the number of visits to site i. -/
def good (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (i : V) (K : ℕ) : ℝ :=
  max 0 ((∑ n ∈ Finset.range (K+1), Angular.coeff u v J t w i n *
    (n * w i ^ (n-1) - Angular.slope u v J 0 w i * w i ^ n)) / Angular.Z u v J t w)

/-- Expected visits in the discarded high-degree part of the single-site series. -/
def high (u v : E → V) (J t : E → ℝ) (d w : V → ℝ) (i : V) (K : ℕ) : ℝ :=
  look d (plus u v J t d) w i (fun y => Angular.tail u v J t y i K)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
