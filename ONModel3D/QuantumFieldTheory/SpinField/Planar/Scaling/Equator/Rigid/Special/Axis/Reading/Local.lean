module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Frame

/-! The same spectral isometry sends compact real windows to actual
joint field vectors and is local on every open physical region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory Critical Margin Vacuum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open Projection (leg Inside Pulses)
open UniqueCFT.Modular.Inclusion
open scoped ContDiff

variable {σ : Measure EnergyPoint} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E}

omit [CompleteSpace E] in
theorem Realizes.leg (h : Realizes J V) {F : RealTest} (hc : HasCompactSupport ⇑F)
    {x : Lp ℂ 2 σ} (hx : ⇑x =ᵐ[σ] read (windowOf F)) : V x = leg J 0 F := by
  exact (h (windowOf F) (windowOf_smooth F) (windowOf_compact hc) x hx).trans
    (congrArg (Projection.leg J 0) (test_windowOf hc))

theorem Realizes.local (h : Realizes J V) (hΩ : G.vacuum = J.vacuum.val)
    (hp : ∀ U : Region, IsOpen U → Pulses J (G.net.alg U) (wedgeCoordinates ⁻¹' U)) :
    Crossing.InNet G V := by
  intro U ho f u hf hc hu hs
  rw [h f hf hc u hu,network,hΩ]
  apply (hp U ho).leg_mem
  have hi := test_inside hf hc hs
  have he : wedgeCoordinates ⁻¹' U = event ⁻¹' (location 0 ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage,location_event,wedgeCoordinates_apply]
  rw [he]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
