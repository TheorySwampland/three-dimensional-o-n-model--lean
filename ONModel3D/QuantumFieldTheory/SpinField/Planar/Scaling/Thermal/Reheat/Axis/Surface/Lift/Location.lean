module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Local

/-! Pass the sharp rectangle readings through the physical disk
algebras, retaining the given covariant time action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Equator.Loop.Time.Light.Plane (rectangle)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Translation H} {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H}
    {M : Set ℂ → VonNeumannAlgebra H}

theorem location (hT : U.Covariant G.net.alg)
    (htime : ∀ s : ℝ, U.op (ofSpaceTime s 0 0) = C s)
    (hm : Monotone M)
    (hball : ∀ y : ℂ, ∀ r > 0, M (Metric.ball y r) ≤ planeNet G.net (Metric.ball y r))
    (hl : ∀ k : Cut, B k ∈ M (rectangle k.d k.e)) :
    Location G C B :=
  ⟨⟨U,hT,htime⟩,fun k y r hr hsub => hball y r hr (hm hsub (hl k))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
