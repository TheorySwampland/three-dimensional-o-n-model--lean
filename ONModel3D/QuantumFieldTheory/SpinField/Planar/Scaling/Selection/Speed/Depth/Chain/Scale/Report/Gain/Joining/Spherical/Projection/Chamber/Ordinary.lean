module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Even
import Mathlib.Tactic.Linarith

/-! On the regular coordinate the background carries its vacuum,
whereas every odd vector already has vacuum value zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

variable (d : Projection.Signed.Data E)

local notation "full" => d.split 1 (by norm_num)
local notation "plus" => d.projection 1 (by norm_num)
local notation "minus" => d.projection (-1) (by norm_num)

set_option maxHeartbeats 900000

theorem positive : Signed full d.spin 1 := by
  refine ⟨fun _ => rfl,fun y => ?_,fun _ => rfl⟩
  have h := d.twice 1 (by norm_num) y.val
  rw [(d.mem_whole _ _).mp y.property] at h
  exact h

theorem vacuum_drop (x : E) : d.sector (-1) x = d.part (-1) x := by
  rw [Projection.Signed.Data.sector,ContinuousLinearMap.comp_apply,d.center_apply,map_sub,
    map_smul,d.part_apply (-1) d.unit,d.fixed,neg_one_smul,add_neg_cancel,
    smul_zero,smul_zero,sub_zero]

theorem negative : Signed minus d.spin (-1) := by
  refine ⟨fun _ => rfl,fun y => ?_,fun x => vacuum_drop d x⟩
  have h := d.sign (-1) (by norm_num) y.val
  rw [(d.mem _ _).mp y.property] at h
  exact h

theorem clear_odd (x : d.space (-1)) : d.value x.val = 0 := by
  have hz := d.clear (-1) x.val
  rwa [(d.mem _ _).mp x.property] at hz

theorem enter_full (x : d.whole 1) :
    Carrier.ingress plus full x = x.val - d.value x.val • d.unit :=
  d.subtract 1 (by norm_num) x

theorem mass_rep (s : J →L[ℝ] d.space 1) (y : J) :
    (d.value.comp (full).push) (Tower.Gate.rep plus full s y) = 0 := by
  let x := (s y).val
  have he : d.sector 1 x = x := (d.mem 1 x).mp (s y).property
  have hx := d.clear 1 x
  rw [he] at hx
  have hs := d.sign 1 (by norm_num) x
  rw [he] at hs
  change d.value (d.part 1 x) = 0
  rw [d.whole_fixed 1 (by norm_num) hs,hx]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
