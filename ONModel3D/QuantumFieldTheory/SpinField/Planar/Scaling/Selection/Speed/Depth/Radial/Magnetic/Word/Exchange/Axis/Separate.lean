module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.OneSite

/-! A displaced child stays outside every raw input used by the distant parent test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (combine one child grouped)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Meet.Mixing.Private (observe)
open Survey (axis)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {ν : ProbabilityMeasure Ω} {S : Finset Site} {L m D : ℕ}
    {P : Sensor A 0 L} {Q : Sensor A 0 (combine m L)}
    {K : Reference.Channel (width m) A} {x : Site}

theorem apart (hc : Meet.Mixing.Interior K) (hD : 4 ≤ D) (hx : ‖x‖ ≤ 2*(width m:ℝ)) :
    Disjoint ({x} : Set Site) (↑(Entry.support K (0,{axis D})) : Set Site) := by
  refine Set.disjoint_left.mpr ?_
  intro y hy hz
  have he : y = x := hy
  change y ∈ K.support {axis D} at hz
  obtain ⟨p,hp,hw⟩ := mem_biUnion.mp hz
  obtain rfl := mem_singleton.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have hr := Critical.mem_box_norm.mp (Meet.Terminal.cell hc ⟨v,hv⟩).property
  change ‖v‖ ≤ (m:ℝ) at hr
  have hb : width m • axis D = axis (D*width m) := by
    simpa only [center,zero_add] using Magnet.scaled_axis m D
  have hh := (norm_sub_le x v).trans (add_le_add hx hr)
  rw [← he,add_sub_cancel_right,hb,Magnet.norm_axis,Nat.cast_mul] at hh
  have h₁ : (m:ℝ) < width m := by exact_mod_cast (by unfold width; omega : m < width m)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_right (width m) hD)
  push_cast at h₂
  linarith only [h₁,h₂,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
