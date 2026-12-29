module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Slice
public import UniqueCFT.Conformal.Pressure.Budget.LocalChange
public import UniqueCFT.Conformal.Pressure.Budget.Rectangle
public import UniqueCFT.Conformal.Pressure.Rectangle
public import UniqueCFT.Conformal.Pressure.RemoteRoom
public import UniqueCFT.Conformal.Pressure.LowerRoom
public import UniqueCFT.Conformal.Modular.Table.RailTests
public import UniqueCFT.Entropy.Pulse.TiltJoin

/-! Construct the physical schedule from finite apertures and a planar exterior bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Pulse
open PulseWord.Algebra Pressure Pressure.Budget Filter

namespace WindowData

variable [TopologicalSpace.SeparableSpace H] {D : CutData K.system}
  (p : WindowData D) (v : Vacuum G.vacuum)

include p v

theorem upper : RemoteUpper G := by
  intro w g f hg hf
  exact upper_rectangle_of_range K D v p.planar p.thin p.horizontal p.rigid p.propagate
    (fun ho σ hσ => slice_tests (S := K.system) v.unit G.locality p.planar p.rigid
      p.horizontal p.propagate ho σ hσ) hg hf

theorem comparison (a : ℝ) : Comparison G a := by
  apply Comparison.of_remote D
  exact fun hg hf => p.upper v hg hf

theorem local_test (a : ℝ) : LocalTest G a := by
  intro L ρ s x i q
  exact RemoteUpper.localTest (p.upper v) D v p.planar p.horizontal p.cost q

theorem rooms (a L : ℝ) : RailRoom D a L := by
  have hu : UpperRoom G a :=
    Comparison.local_room v p.planar p.horizontal p.cost (p.comparison v a) D
      (fun _ => RailTests.of_system D p.planar (Pressure.Budget.reflection K))
  exact ⟨fun e => hu e,fun e => lower_room D v.unit hu e,
    fun {i _} _ => remote_room D v.unit p.horizontal hu i.val⟩

theorem truncated (a L : ℝ) : WindowRoom D a L := by
  refine ⟨p.rooms v a L,RailRoom.plain (p.rooms v a) v.unit,?_⟩
  intro i
  refine Eventually.of_forall fun n => ?_
  obtain ⟨x,y,ℓ,t,c,hy,hℓ,ht,hz⟩ :=
    truncateRail_localized D p.propagate p.horizontal i.val n
  obtain ⟨_,_,he⟩ := p.exterior
  exact SeparatedWindow.of_rectangle K v.unit p.planar p.outer he c hy hℓ ht hz

theorem schedule (V : RailMotion G.net G.vacuum 1) : RailSchedule G.net G.vacuum 1 where
  local_net := G.locality
  cyclic := G.cyclic
  tests _ := RailTests.of_system D p.planar (Pressure.Budget.reflection K)
  windows L := (p.truncated v _ L).windows v.unit V _
    (rejoin_of_plane D p.propagate p.horizontal p.annular)

end WindowData

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
