module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Stage

/-! A vacuum equivalence identifies the real time translations and
therefore their values on the positive imaginary axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Equator.Peak.Wall.Width.Intrinsic
open Equator.Rigid.Special.Axis.Dilation (Space Speed core forward unit along_apply)
open Thermal.Dose.Transport.Physical (inversion scaling disk_standard radial radial_apply unitRadial unit_mem)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion Translation Point ofSpaceTime)
open UniqueCFT.Entropy.Planar (represent)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Diamond.Domain (vertical)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K}
    {R : ℝ → Motion H} {R' : ℝ → Motion K} {U : H ≃ₗᵢ[ℂ] K}

theorem clock (s : Space G T R) (s' : Space G' T' R')
    (hu : U G.vacuum = G'.vacuum)
    (he : ∀ O : Set Point, represent U (G.net.alg O) = G'.net.alg O)
    {a : ℝ} (ha : 0 ≤ a) (x : H) :
    U (heat s.clock a x) = heat s'.clock a (U x) := by
  have hi (X : Set ℂ) (hX : IsOpen X) :
      represent U (planeNet G.net X) = planeNet G'.net X := by
    rw [planeNet_open _ hX,planeNet_open _ hX]
    exact he _
  have hr (t : ℝ) : U (s.clock.act t x) = s'.clock.act t (U x) := by
    rw [s.clock_continues,s'.clock_continues,along_apply,along_apply]
    rw [show t • unit = ofSpaceTime t 0 0 by ext <;> simp [unit,ofSpaceTime]]
    exact intertwine_time s.covariant s'.covariant s.fixed s'.fixed s.spectrum s'.spectrum hu hi t x
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hb : UniqueCFT.Diamond.Domain.UpperBound
      (fun z => A (s.clock.act z x)) ‖x‖ :=
    ⟨A.differentiable.comp_differentiableOn (s.clock.upper x).hol,
      A.continuous.comp_continuousOn (s.clock.upper x).cont,
      fun z hz => (U.norm_map _).trans_le ((s.clock.upper x).bound z hz)⟩
  exact hb.unique
    ((s'.clock.upper (U x)).mono (U.norm_map x).le) hr
    (by simpa using ha : 0 ≤ (vertical a).im)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
