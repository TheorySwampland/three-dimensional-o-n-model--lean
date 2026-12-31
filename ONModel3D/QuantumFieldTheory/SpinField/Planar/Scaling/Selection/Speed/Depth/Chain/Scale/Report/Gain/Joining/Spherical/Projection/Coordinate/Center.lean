module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Section
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The normalized scalar functional and the common reversal
produce two complementary centered sectors. The projection is
written directly on graph measures, prior to changing the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Signed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  spin : E →L[ℝ] E
  value : E →L[ℝ] ℝ
  unit : E
  fixed : spin unit = unit
  valid : value unit = 1
  involutive : Function.Involutive spin
  even : ∀ x, value (spin x) = value x

namespace Data

variable (a : Data E) (ε : ℝ)

def center : E →L[ℝ] E := 1 - a.value.smulRight a.unit
def part : E →L[ℝ] E := (2:ℝ)⁻¹ • (1 + ε • a.spin)
def sector := (a.part ε).comp a.center

theorem center_apply (x : E) : a.center x = x - a.value x • a.unit := rfl
theorem part_apply (x : E) : a.part ε x = (2:ℝ)⁻¹ • (x + ε • a.spin x) := rfl

theorem centered (x : E) : a.value (a.center x) = 0 := by
  rw [a.center_apply,map_sub,map_smul,a.valid,smul_eq_mul,mul_one,sub_self]

theorem clear (x : E) : a.value (a.sector ε x) = 0 := by
  rw [sector,ContinuousLinearMap.comp_apply,part_apply,map_smul,map_add,map_smul,
    a.even,a.centered,smul_zero,zero_add,smul_zero]

theorem sign (hε : ε^2 = 1) (x : E) : a.spin (a.sector ε x) = ε • a.sector ε x := by
  rw [sector,ContinuousLinearMap.comp_apply,part_apply,map_smul,map_add,map_smul,
    a.involutive,smul_comm ε (2:ℝ)⁻¹,smul_add ε,smul_smul ε ε,← sq,hε,one_smul,add_comm]

theorem restore {x : E} (hx : a.value x = 0) (he : a.spin x = ε • x) (hε : ε^2 = 1) :
    a.sector ε x = x := by
  rw [sector,ContinuousLinearMap.comp_apply,center_apply,hx,zero_smul,sub_zero,part_apply,
    he,smul_smul ε ε,← sq,hε,one_smul,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

def space := (a.sector ε - 1).ker

theorem mem (x : E) : x ∈ a.space ε ↔ a.sector ε x = x := by
  change a.sector ε x - x = 0 ↔ _
  exact sub_eq_zero

def projection (hε : ε^2 = 1) : Projection.Section E (a.space ε) where
  push := (a.space ε).subtypeL
  pull := (a.sector ε).codRestrict (a.space ε) fun x =>
    (a.mem ε _).mpr (a.restore ε (a.clear ε x) (a.sign ε hε x) hε)
  identity y := Subtype.ext ((a.mem ε _).mp y.property)

theorem fit (b : Data F) (hε : ε^2 = 1) (Q : E →L[ℝ] F)
    (hs : ∀ x, Q (a.spin x) = b.spin (Q x)) (hv : ∀ x, b.value (Q x) = a.value x)
    (hu : Q a.unit = b.unit) :
    (a.projection ε hε).Fits (b.projection ε hε) Q := by
  intro x
  change Q (a.sector ε x) = b.sector ε (Q x)
  simp only [sector,ContinuousLinearMap.comp_apply,part_apply,center_apply,
    map_smul,map_add,hs,map_sub,hv,hu]

end Data
end Signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
