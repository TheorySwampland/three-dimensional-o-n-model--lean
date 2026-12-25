module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Volume

/-! Test the joint bound for the remaining squared radii and two-point
functions by a scalar plus a linear combination. In folded angles the
two external labels of a mirror difference occupy the sine coordinates.
The radius in this file is the square root of the residual parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

abbrev Sample (I : Type) := (I → Circle) × (I → Circle)
abbrev Pay (I : Type) := (I → I → ℝ) →L[ℝ] ℝ

variable {I E : Type}

def law (I : Type) [Fintype I] : Measure (Sample I) :=
  (product I).prod (product I)

instance (I : Type) [Fintype I] : IsProbabilityMeasure (law I) := by
  unfold law
  infer_instance

def first (r : I → ℝ) (z : Sample I) (i : I) := r i * re (z.2 i)

def second (r : I → ℝ) (z : Sample I) (i : I) := r i * im (z.2 i)

def word (x : I → ℝ) (l : List I) : ℝ := (l.map x).prod

def signal (u : I → Circle) (y : I → ℝ) (i j : I) : ℝ :=
  2 * re (u i / u j) * y i * y j

def Admissible (P : Pay I) : Prop :=
  ∀ A B : I → I → ℝ, A ≤ B → (∀ i, A i i = B i i) → P A ≤ P B

variable [Fintype E] (g : Graph I E)

def energy (u : I → Circle) (x y : I → ℝ) : ℝ :=
  ∑ e, 2 * g.coupling e * re (u (g.left e) / u (g.right e)) *
    (x (g.left e) * x (g.right e) + y (g.left e) * y (g.right e))

def cost (c : ℝ) (P : Pay I) (u : I → Circle) (x y : I → ℝ) : ℝ :=
  (c + P (signal u y)) * Real.exp (energy g u x y)

variable [Fintype I]

/-- Residual comparison after all paths touching the plane have been removed. -/
def Lower (c : ℝ) (P : Pay I) : Prop :=
  ∀ t : I → ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ c + P (response g t)

/-- The real factors correspond to legs entering from the fixed plane.
The center charge records the untouched orientation of the disclosed paths. -/
def read (c : ℝ) (P : Pay I) (r : I → ℝ) (p : XY.Charge I) (l : List I) : ℝ :=
  ∫ z, re (p z.1) * word (first r z) l *
    cost g c P z.1 (first r z) (second r z) ∂law I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
