module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Linearization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Closed

/-! A finite stack of registered layer changes ending in a direct
partition evaluation. Operators beyond the stopping depth are unused. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Filter Finset Real
open scoped Classical Topology

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ}

structure Stack (V : ℕ → Type) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (N : ℕ) (R C L : ℝ) where
  layer : ∀ i, Layer (V i)
  combine : ∀ i, i < N → Layer.Combine (layer i) (layer (i+1)) R C L
  compatible : ∀ i h, (combine i h).Compatible
  symmetric : ∀ i h, (combine i h).Symmetric
  raw : ∀ i h, (combine i h).Raw
  linear : ∀ i h, ‖(combine i h).first‖ ≤ L-1
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  f : E → ℂ
  ι : V N →L[ℝ] E
  B : ℝ
  terminal : Terminal.Control f ι (layer N).Z (layer N).sign R B C L (layer N).count

attribute [instance] Stack.norm Stack.complex

namespace Stack

variable (g : Stack V N R C L)

def T (i : ℕ) : V i → V (i+1) :=
  if h : i < N then (g.combine i h).transfer else 0

def D (i : ℕ) : V i → V i →L[ℝ] V (i+1) :=
  if h : i < N then (g.combine i h).derivative else 0

def P (i : ℕ) : V i → ℝ :=
  if h : i < N then (g.layer i).pressure (g.combine i h).scalar.a
  else fun x => log ((g.layer i).Z x) / (g.layer i).count

end Stack

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
