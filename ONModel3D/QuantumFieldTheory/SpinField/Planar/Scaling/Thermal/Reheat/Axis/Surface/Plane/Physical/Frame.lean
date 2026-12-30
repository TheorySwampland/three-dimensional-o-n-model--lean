module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Pulse.Local

/-! From a causal time-zero net to the spacetime ground. A local reading
in any enclosing rectangle gives the disk localization used by magnetic
probes on this very same ground. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical

open Equator.Loop.Time
open Light.Plane (rectangle)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The data needed to pass from horizontal sections to a spacetime net. -/
structure Frame (Ω : H) (N : Set ℂ → VonNeumannAlgebra H) (T : Translation H)
    (C : ℂ → H →L[ℂ] H) : Prop where
  generated : Generated N
  speed : Lower.Surface.Speed T N
  spatial : Lower.Surface.Spatial T N
  cyclic : ∀ D : Set ℂ, IsOpen D → D.Nonempty → Cyclic (N D) Ω
  vacuum : ∀ p, T.op p Ω = Ω
  outer : Notch.Outer N
  clock : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = C s

namespace Frame

variable {Ω : H} {N : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {C : ℂ → H →L[ℂ] H} (P : Frame Ω N T C)

def model : Ground H :=
  Lower.Surface.openGround (Lower.Surface.ground P.speed P.generated P.vacuum P.cyclic)

theorem model_vacuum : P.model.vacuum = Ω := rfl

theorem covariant : T.Covariant P.model.net.alg :=
  P.spatial.covariant P.generated

theorem compatible : Notch.Compatible N P.model.net :=
  Lower.Surface.open_compatible T P.generated

theorem section_eq {D : Set ℂ} (hd : IsOpen D) : planeNet P.model.net D = N D :=
  Lower.Surface.plane_eq P.model.locality P.compatible P.outer hd

theorem plane_compatible : Notch.Compatible (planeNet P.model.net) P.model.net :=
  Lower.Surface.plane_compatible P.model.locality P.compatible P.outer

theorem plane_outer : Notch.Outer (planeNet P.model.net) :=
  Lower.Surface.plane_outer P.model.locality P.compatible P.outer

theorem location {B : Lift.Cut → H →L[ℂ] H}
    (hB : ∀ b, B b ∈ N (rectangle b.d b.e)) : Lift.Location P.model C B := by
  refine ⟨⟨T,P.covariant,P.clock⟩,fun b y r _ hs => ?_⟩
  rw [P.section_eq Metric.isOpen_ball]
  exact P.generated.mono hs (hB b)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical
end
