module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The cap normalization sends every strict exterior point inside the radius-two disk in its own polar chart. In particular the two exterior images occupy opposite open hemispheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Lens (View pole pole_norm)
open Atlas (north north_norm openDomain)
open UniqueCFT.Kelvin (inv)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ} {x : Leg}

def Outside (c : Point 2) (r : ℝ) (x : Leg) := r < QFTInfra.Foundation.radius (x.1-c)

theorem Outside.ne (hx : Outside c r x) (hr : 0 < r) : x.1 ≠ c := by
  intro h
  have he := hr.trans hx
  simp [h,QFTInfra.Foundation.radius] at he

theorem Outside.avoid (hx : Outside c r x) (v : View F c r) : x.1 ≠ v.pole :=
  fun h => hx.not_ge (h.symm ▸ v.inside)

theorem Outside.short (hx : Outside c r x) (v : View F c r) :
    QFTInfra.Foundation.radius (v.normalize x.1) < 2 := by
  have hr := v.pos
  have ha := hx.avoid v
  have hh := hx.ne hr
  have hs : QFTInfra.Foundation.radius (v.pole-c) < r := by
    linarith only [v.room,show 0 < v.scale.val from v.scale.property]
  have hp := Stress.Geometry.radius_pos (sub_ne_zero.mpr ha)
  have hu := sub_pos.mpr (pow_lt_pow_left₀ hs (Mobius.radius_nonneg _) (by decide : (2:ℕ) ≠ 0))
  have hd := sub_pos.mpr (pow_lt_pow_left₀ hx hr.le (by decide : (2:ℕ) ≠ 0))
  have ht := identity (sub_ne_zero.mpr hh) r (v.pole-c)
  rw [sub_sub_sub_cancel_right,show turn r (x.1-c)-(v.pole-c) = reflected c r x.1-v.pole
    by unfold reflected; abel] at ht
  rw [← sq_lt_sq₀ (Mobius.radius_nonneg _) zero_le_two,normalized_square v hh ha]
  field_simp
  linarith only [ht,mul_pos hu hd]

theorem Outside.upper (hx : Outside c r x) (v : View F c r) :
    0 < 2*Atlas.unit (side v x).1-1 := by
  have hu := pow_lt_pow_left₀ (hx.short v) (Mobius.radius_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [center,sub_pos,Atlas.unit,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [hu]

theorem Outside.domain {z : Atlas.Space} (hx : Outside c r x) (v : View F c r)
    (hz : z 3 = 0) (b : Bool) :
    (side v x).1 ∈ openDomain (pole b) z := by
  intro he
  have hu := hx.upper v
  rw [← Lens.height b,he,show (-z) 3 = 0 by change -(z 3) = 0; rw [hz,neg_zero],
    neg_zero,ite_self] at hu
  exact hu.false

theorem Outside.separate {y : Leg} (hx : Outside c r x) (hy : Outside c r y)
    (v : View F c r) :
    Atlas.chart (pole true) (side v x).1 ≠ Atlas.chart (pole false) (side v y).1 := by
  have hu := hx.upper v
  have hv := hy.upper v
  rw [← Lens.height true,ite_eq_left (by decide)] at hu
  rw [← Lens.height false,ite_eq_right (by decide)] at hv
  intro he
  rw [he] at hu
  linarith only [hu,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
