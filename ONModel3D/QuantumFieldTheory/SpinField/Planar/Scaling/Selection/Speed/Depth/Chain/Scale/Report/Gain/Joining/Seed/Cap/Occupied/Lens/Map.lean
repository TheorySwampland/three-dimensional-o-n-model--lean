module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The chosen chart is one Euclidean inversion followed by the
period similarity. Its center is within the deleted cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.View

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open UniqueCFT.Kelvin (inv)
open Atlas (north)

local notation "length₀" => QFTInfra.Foundation.radius

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ} (v : View F c r)

def axis := -Atlas.chart north v.pole

theorem norm_axis : ‖v.axis‖ = 1 := (norm_neg _).trans (Atlas.chart_norm ..)

theorem axis_ne : v.axis ≠ north := by
  intro h
  exact Atlas.chart_ne Atlas.north_norm v.pole (neg_eq_iff_eq_neg.mp h)

theorem axis_pole : Atlas.pole v.axis = v.pole := by
  rw [Atlas.pole,axis,neg_neg,Atlas.coord_chart]

theorem near : dist (-v.axis) (Atlas.chart north c) ≤ r := by
  rw [axis,neg_neg]
  exact (Atlas.chart_short ..).trans v.inside

theorem axis_factor : Atlas.modulus v.axis = 4 + length₀ v.pole^2 := by
  rw [Atlas.modulus,v.axis_pole,Atlas.unit]
  have h := sq_nonneg (length₀ v.pole)
  field_simp

theorem inverse (x : Point 2) (hx : x ≠ v.pole) :
    Atlas.change north v.axis x = (4+length₀ v.pole^2) • inv (x-v.pole) + v.pole := by
  have hd : x ∈ Atlas.openDomain v.axis north := by
    intro he
    rw [← Atlas.pole_chart v.norm_axis v.axis_ne,v.axis_pole] at he
    exact hx (Atlas.chart_inj _ he)
  have he := Atlas.pole_change v.norm_axis v.axis_ne hd
  rw [v.axis_pole,v.axis_factor] at he
  refine Eq.trans ?_ he
  funext i
  simp only [Atlas.change,Atlas.coord,Atlas.chart,Atlas.swing_self]

def normalize (x : Point 2) := v.scale.val • Atlas.change north v.axis x + v.shift

theorem formula (x : Point 2) (hx : x ≠ v.pole) :
    v.normalize x =
      (2/r) • ((r^2-length₀ (v.pole-c)^2) • inv (x-v.pole) - (v.pole-c)) := by
  have hr := v.pos
  have he : v.scale.val*(4+length₀ v.pole^2) = 2/r*(r^2-length₀ (v.pole-c)^2) := by
    rw [div_mul_eq_mul_div,eq_div_iff hr.ne',mul_right_comm]
    exact v.balance
  rw [normalize,v.inverse x hx,shift,smul_add,smul_smul,he,
    smul_sub (2/r) ((r^2-length₀ (v.pole-c)^2) • inv (x-v.pole)) (v.pole-c),smul_smul]
  rw [← sub_eq_add_neg,add_comm _ (v.scale.val • v.pole),add_sub_add_left_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.View
end
