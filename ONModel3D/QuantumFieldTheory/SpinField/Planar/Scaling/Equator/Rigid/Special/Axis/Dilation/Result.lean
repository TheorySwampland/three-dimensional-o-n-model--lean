module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Region

/-! The modular group of the future cone dilates the whole net of a physical
vacuum with the disk and ray laws. In particular every dilation of the plane
is implemented on the planar net by a unitary that fixes the vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Pulse (Propagates planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Entropy.Sweep (PlanarMap)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}
    (S : Space G T R) (K : Kinematics G) (hD : DiskLaw G) (hP : Propagates G.net) (hY : Rays G)

include S K hD hP hY

/-- The dilation of the net, with the modular group of the future cone as its unitaries. -/
theorem Space.dilates : Dilates G T (dilation (S.speed K hD hP hY).future) :=
  (S.speed K hD hP hY).dilates S

theorem Space.planar (s : ℝ) (hs : 0 < s) :
    PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => s • z) :=
  (S.dilates K hD hP hY).planar s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
