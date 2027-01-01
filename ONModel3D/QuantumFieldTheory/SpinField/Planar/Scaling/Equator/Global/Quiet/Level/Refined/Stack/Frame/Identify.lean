module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Left
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read the inequalities of the two caps from their pinned poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


private theorem compare {x n : Space} {d j a : ℝ} (hn : 0 < n 2)
    (he : d = n 0*√(1-a^2)+n 1*j) :
    d < ⟪n,x⟫ ↔ above a (coeff n) (tilt n) j x := by
  rw [he,dot,Matrix.vec3_dotProduct,above,coeff,tilt]
  change n 0*√(1-a^2)+n 1*j < n 0*x 0+n 1*x 1+n 2*x 2 ↔ _
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem read_left {i : Input C D} {r : ℝ} {Q : Rigid} (hr : r ∈ widths)
    (ha : Q (i.mark r) = place i.a)
    (hq : Q (hub (i.zoom r) i.g r i.b) = i.other r) (hp : 0 < i.other r 2) (z : ℂ) :
    z ∈ K i.g r i.b ↔ above i.a (coeff (i.other r)) (tilt (i.other r))
      (-i.a) (Q (lift (i.zoom r) z)) := by
  have hz := zero_lt_one.trans_le (i.zoomed hr).1
  have hs := size_pos (lt_of_lt_of_le (by norm_num) (i.wide.size r hr).1) i.b
  rw [K,inside hz hs,← Q.inner_map_map]
  change _ < ⟪Q (hub (i.zoom r) i.g r i.b),_⟫ ↔ _
  rw [hq]
  apply compare hp
  rw [← on_circle (i.zoom r) (i.marker.edge r hr),← Q.inner_map_map]
  change ⟪Q (hub (i.zoom r) i.g r i.b),Q (i.mark r)⟫ = _
  rw [hq,ha,dot,Matrix.vec3_dotProduct]
  change _ + i.other r 2*0 = _
  rw [mul_zero,add_zero]
  rfl

theorem read_right {i : Input C D} {r : ℝ} {Q : Rigid} (hr : r ∈ widths)
    (ha : i.a ≤ 1/10000) (hq : Q (i.spindle r) = i.target r) (hp : 0 < i.rise r) (z : ℂ) :
    z ∈ K i.g r i.c ↔ above i.a (coeff (i.target r)) (tilt (i.target r))
      i.a (Q (lift (i.zoom r) z)) := by
  have hz := zero_lt_one.trans_le (i.zoomed hr).1
  have hs := size_pos (lt_of_lt_of_le (by norm_num) (i.wide.size r hr).1) i.c
  rw [K,inside hz hs,← Q.inner_map_map]
  change i.margin r < ⟪Q (i.spindle r),_⟫ ↔ _
  rw [hq]
  apply compare (n := i.target r) hp
  have ht : 0 < 1-i.a^2 := by linarith only [pow_le_pow_left₀ i.chord.1.le ha 2]
  have hh : 0 < i.chordHeight := Real.sqrt_pos.mpr ht
  have hx := i.chord.1
  change i.margin r = i.depth r*i.chordHeight+i.shift r*i.a
  rw [depth,shift]
  field_simp
  ring

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
