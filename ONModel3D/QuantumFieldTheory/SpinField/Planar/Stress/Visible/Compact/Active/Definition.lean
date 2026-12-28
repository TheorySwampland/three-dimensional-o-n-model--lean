module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Coordinate

/-!
# One active stress against exterior magnetic points

Use a single positive coordinate half-width. The limiting value will
be characterized only on configurations separated from one another
and from the local insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace


/-- The limiting one-stress reading. -/
def active (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) (A : Tensor)
    {m : ℕ} (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t => split G c Δ B 1 ![A] ![x] ![t] m l y)

namespace Active

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}

/-- A separated configuration of the stress and the magnetic points. -/
def domain (m : ℕ) : Set (Config 2 (m+1)) := {v | Function.Injective (withCenter v)}

/-- The integrated lattice reading with the center of the local insertion pinned. -/
def pin (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2) (t : ℝ)
    (j : ℕ) (u : Site) (v : Fin m → Site) : ℝ :=
  pairing ν (read Z z Δ B ![A] ![u] ![t] j) (spinWord z (mesh (n j)) l v)

end Active

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
