module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A support can carry a scalar part until its next transfer.
Use the full even graph space at the output, and extract the
vacuum when the graph next becomes an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Signed.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Signed.Data E)

def whole (ε : ℝ) := (d.part ε - 1).ker

theorem mem_whole (ε : ℝ) (x : E) : x ∈ d.whole ε ↔ d.part ε x = x :=
  sub_eq_zero

theorem twice (ε : ℝ) (h : ε^2 = 1) (x : E) :
    d.spin (d.part ε x) = ε • d.part ε x := by
  rw [part_apply,map_smul,map_add,map_smul,d.involutive,smul_comm ε (2:ℝ)⁻¹,smul_add ε,
    smul_smul ε ε,← sq,h,one_smul,add_comm]

theorem whole_fixed (ε : ℝ) (h : ε^2 = 1) {x : E} (hx : d.spin x = ε • x) :
    d.part ε x = x := by
  rw [part_apply,hx,smul_smul,← sq,h,one_smul,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

def split (ε : ℝ) (h : ε^2 = 1) : Projection.Section E (d.whole ε) where
  push := (d.whole ε).subtypeL
  pull := (d.part ε).codRestrict (d.whole ε) fun x =>
    (d.mem_whole ε _).mpr (d.whole_fixed ε h (d.twice ε h x))
  identity y := Subtype.ext ((d.mem_whole ε _).mp y.property)

theorem center_spin (x : E) : d.center (d.spin x) = d.spin (d.center x) := by
  rw [center_apply,center_apply,map_sub,map_smul,d.even,d.fixed]

theorem center_part (ε : ℝ) (x : E) : d.center (d.part ε x) = d.part ε (d.center x) := by
  rw [part_apply,part_apply,map_smul,map_add,map_smul,center_spin]

theorem forget (ε : ℝ) (h : ε^2 = 1) (x : E) :
    (d.projection ε h).pull ((d.split ε h).push ((d.split ε h).pull x)) =
      (d.projection ε h).pull x := by
  apply Subtype.ext
  change d.part ε (d.center (d.part ε x)) = d.part ε (d.center x)
  rw [center_part]
  exact d.whole_fixed ε h (d.twice ε h _)

theorem subtract (ε : ℝ) (h : ε^2 = 1) (x : d.whole ε) :
    (d.projection ε h).push ((d.projection ε h).pull x.val) = x.val - d.value x.val • d.unit := by
  change d.part ε (d.center x.val) = _
  rw [← center_part,(d.mem_whole ε _).mp x.property,center_apply]

theorem odd_zero (x : d.whole (-1)) : d.value x.val = 0 := by
  have he := d.twice (-1) (by norm_num) x.val
  rw [(d.mem_whole _ _).mp x.property] at he
  have hh := d.even x.val
  rw [he,map_smul,smul_eq_mul] at hh
  linarith

end Signed.Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
