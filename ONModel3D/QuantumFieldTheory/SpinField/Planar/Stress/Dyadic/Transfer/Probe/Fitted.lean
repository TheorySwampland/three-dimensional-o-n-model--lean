module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite

/-! Two small shells at the root of a retained table control its own
long tuples. The comparison with the full table uses a separate,
larger region at that same root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Mesh Posterior Scaling
open Mesh.Root (Nets)
open Mesh.Root (Trim)
open Mesh.Chain.Detector (joint)

def centerTV {J : Type} [Fintype J] (ν : Grid.Law) (U : Grid.Table J)
    (b : Spacing) (h w E : ℝ) : Prop :=
  ∀ δ, Nets.shellScale δ → Height.Endpoint.tv ν U.signal
    (Support.inner b (U.pos U.root) (δ * w))
    (Support.exterior U b h (U.pos U.root) (δ * w)) ≤ E

def Fitted {I : Type} [Fintype I] (T : Grid.Table (I ⊕ Fin 2)) (ν : Grid.Law)
    (b : Spacing) (u : Test) (h w m E G : ℝ) : Prop :=
  ∀ j, T.pos j ∈ Support.active u →
    ∃ (J : Type) (_ : Fintype J) (U : Grid.Table J) (e : J ↪ I ⊕ Fin 2),
      Trim {T with root := j} U e (100 * w) ∧
      localTV T U ν b h w ≤ E ∧ centerTV ν U b h w E ∧ Probe.Weighted ν T U e m G

/-- The common price of one physical derivative, before summing the
rigid labels and the free position. -/
def channelPrice (h a B D E : ℝ) : ℝ :=
  h⁻¹ ^ 3 * (coefficient a B * (D + D) ^ 6 * Real.sqrt (Real.sqrt E))

def motionSlots (R : ℝ) : ℝ := 8 * (1 + R)

def axisPrice (h a B D R E : ℝ) : ℝ :=
  (6 * motionSlots R) ^ 3 * (2 * channelPrice h a B D E)

def shiftPrice (h a B D R E : ℝ) : ℝ :=
  (D + 1) * axisPrice h a B D R E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Price
end
