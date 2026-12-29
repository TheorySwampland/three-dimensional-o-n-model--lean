module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Island
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Recovery

/-! Circle removal from compact graph localization and the original planar lattice measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Entropy.PulseWord.Algebra
open Arm.Opening.Guard (spot Flat)
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}
  [TopologicalSpace.SeparableSpace H] {T : Translation H} {d s δ : ℝ}

theorem physical_circles (hν : IsFreeBoundaryState betaChi ν)
    (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs G.vacuum (planeNet G.net) t V)
    (he : Enlargement G.vacuum (planeNet G.net) t V)
    (hr : PlanarRigid G.vacuum (planeNet G.net)) :
    ∀ r : ℝ, 0 < r → CircleCover (planeNet G.net) r := by
  refine circles hν ht hV hΩ hm hr hc hp he ?_
  intro f r hpos
  have hR := radius_top ht hpos
  have hthin := thin hν hV ht hΩ hm K hT R hc hi hp he f hpos
  exact narrow hR (island hν f) (tube hν hR (caps hν hR hthin (complete hν f)))

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
