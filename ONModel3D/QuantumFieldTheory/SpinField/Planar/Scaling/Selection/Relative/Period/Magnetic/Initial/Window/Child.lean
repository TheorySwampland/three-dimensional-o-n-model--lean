module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center

/-! The two affine views used by the detector are a common dilation
and, within it, any one of the children of the actual update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open Network Network.Flow MeasureTheory Critical
open Letter.Packet.Sensor (D)
open Letter.Packet.Field (child)
open Stress.Multiple.Expansion.Window (placeTest_comp)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (power_width)
open Packing (Grid)
open Slot (scale)

variable {κ : Type} {F : Network.Flow.Frame κ} {μ : FieldLaw 2}
    {d : ℝ} {B : ℕ} (hm : Stress.ConformalLaw μ d) (hB : _root_.Odd B)
    (he : F.ratio.val = B)

include hm hB he

theorem dilation (n : ℕ) :
    View μ d (scale F n) 0 (D d ((B^n-1)/2)) := by
  let m := (B^n-1)/2
  have hs : scale F n = Recovery.Letter.Bump.mesh m := by
    apply Subtype.ext
    rw [Slot.scale_val,he]
    change _ = (Stress.Fixed.Construction.Mesh.Root.Block.width ((B^n-1)/2):ℝ)⁻¹
    rw [power_width hB,Nat.cast_pow]
  rw [hs]
  refine ⟨Letter.Packet.Sensor.preserving hm _,fun i f ω => ?_⟩
  let j : Grid m := ⟨0,mem_box_norm.mpr (by simp)⟩
  have hp := Letter.Packet.Sensor.placed d m j f i ω
  have ht : Reference.translate j.val = ContinuousLinearMap.id ℝ (SpinTest 2) := by
    apply ContinuousLinearMap.ext
    intro f
    apply SchwartzMap.ext
    intro x
    change f (x - fun k => (((0 : Site) k : ℤ) : ℝ)) = f x
    simp
    exact congrArg f (sub_zero x)
  rw [ht,ContinuousLinearMap.comp_id,Recovery.Letter.Restart.tile] at hp
  have hz : Stress.Fixed.Construction.Mesh.Root.embed j.val = 0 := map_zero _
  rw [hz,smul_zero] at hp
  exact hp

theorem cell (n : ℕ) {m : ℕ} (j : Grid m) :
    View μ d (scale F n * Recovery.Letter.Bump.mesh m)
      ((scale F n).val • Report.center j)
      (fun ω => child d m (D d ((B^n-1)/2) ω) j.val) := by
  have hd := dilation hm hB he n
  refine ⟨(Letter.Packet.Field.Mixture.preserving hm m j.val).comp hd.preserves,?_⟩
  intro i f ω
  refine (Letter.Packet.Sensor.placed d m j f i _).trans ?_
  rw [hd.places,Recovery.Letter.Restart.tile,placeTest_comp,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
