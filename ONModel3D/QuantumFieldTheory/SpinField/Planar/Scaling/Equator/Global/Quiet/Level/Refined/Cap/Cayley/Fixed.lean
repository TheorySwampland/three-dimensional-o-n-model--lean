module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Curve

/-! In the original chart the even part, including the vacuum
subtraction, is independent of the chosen inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Cap.Scalar (Test Quadrant part)
open Level.Even.Sign (antipode)
open Disk (toDisk scale_keeps)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ s : ℝ} (d : Scalar.Law Q c Δ)
    (k : Keeps Q antipode)

local notation "C" => toDisk d.scales d.conformal d.plane one_pos
local notation "Ω" => Planar.Recovery.Plane.vacuum Q

theorem circle_part (b : Test Q c) : C (Scalar.part k b.wave) = Scalar.part k (transform d b).wave := by
  have hv : C Ω = Ω := Disk.lawCircle_vacuum d.scales d.conformal d.plane pole positive
  have he : C b.wave = (transform d b).wave := b.circle_wave d pole positive
  have hh : C (k.act b.wave) = k.act (transform d b).wave := b.reverse_circle k d pole positive
  have hm := (C).inner_map_map Ω b.wave
  rw [hv,he] at hm
  rw [Scalar.part,Scalar.part,map_sub,map_smul,map_add,map_smul,hh,he,hv,hm]

theorem scale_part (b : Test Q c) (hs : 0 < s) :
    (scale_keeps d.scales hs).act (Scalar.part k (b.resize d.scales hs).wave) = Scalar.part k b.wave := by
  let l := scale_keeps d.scales hs
  have he : l.act (b.resize d.scales hs).wave = b.wave := by
    rw [Test.resize_wave]
    exact l.act_symm _
  have hh : l.act (k.act (b.resize d.scales hs).wave) = k.act b.wave := by
    rw [Test.reverse_resize]
    exact l.act_symm _
  have hm := l.act.inner_map_map Ω (b.resize d.scales hs).wave
  rw [l.act_vacuum,he] at hm
  change l.act _ = _
  rw [Scalar.part,Scalar.part,map_sub,map_smul,map_add,map_smul,he,hh,l.act_vacuum,← hm]

theorem fixed (a : Quadrant Q c) (hs : s ∈ Ioc (0:ℝ) 1) :
    C (Scalar.part k (a.val.turn d.tilts a.property).wave) =
      (scale_keeps d.scales hs.1).act
        (C (Scalar.part k ((curve d a s).val.turn d.tilts (curve d a s).property).wave)) := by
  rw [read d a hs,circle_part d,circle_part d,tilted,involution,scale_part d]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
