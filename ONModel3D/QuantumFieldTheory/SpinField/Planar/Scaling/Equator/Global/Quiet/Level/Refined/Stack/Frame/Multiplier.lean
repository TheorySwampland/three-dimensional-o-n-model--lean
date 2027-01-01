module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Identify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The normal component is the positive scale relating the two equations. -/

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



theorem measured {f : Input C D → ℝ → ℝ} (h : Bound (basis C D) f)
    (hp : Positive (basis C D) f) :
    ∃ B ≥ (1:ℝ), ∀ᶠ i in basis C D, ∀ E ≥ B,
      (∀ r ∈ widths, f i r ∈ Icc (1/E) E) ∧ Steady E (f i) := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨c,hc,hk⟩ := hp
  refine ⟨max A (1/c),ha.trans (le_max_left ..),?_⟩
  filter_upwards [hf,hk] with i hi hj E he
  have hg := (le_max_left ..).trans he
  have ht : 0 < E := zero_lt_one.trans_le (ha.trans hg)
  refine ⟨fun r hr => ⟨?_,((le_abs_self _).trans (hi.1 r hr)).trans hg⟩,
    fun r hr t hw => (hi.2 r hr t hw).trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _))⟩
  have hd := (le_max_right ..).trans he
  rw [div_le_iff₀ hc,mul_comm] at hd
  exact ((div_le_iff₀ ht).mpr hd).trans (hj r hr)

variable {i : Input C D} {r : ℝ} {Q : Rigid}

theorem measure {n : Space} {x j : ℝ}
    (hr : r ∈ widths) (hq : Q (hub (i.zoom r) i.g r x) = n)
    (hn : 0 < n 2) (he : level (i.zoom r) i.g r x = n 0*√(1-i.a^2)+n 1*j)
    (z : ℂ) : n 2 * value i.a (coeff n) (tilt n) j (Q (lift (i.zoom r) z)) =
      residual (i.zoom r) i.g r x z := by
  have hx : ⟪n,Q (lift (i.zoom r) z)⟫ - (n 0*√(1-i.a^2)+n 1*j) =
      -residual (i.zoom r) i.g r x z := by
    rw [← he,← hq,Q.inner_map_map,hub,level,equation,gap (i.normal_one hr),residual,dist_eq_norm]
    ring
  rw [dot,Matrix.vec3_dotProduct] at hx
  rw [value,coeff,tilt,← neg_neg (residual _ _ _ _ _),← hx]
  field_simp
  ring

theorem measure_left (hr : r ∈ widths) (ha : Q (i.mark r) = place i.a)
    (hq : Q (hub (i.zoom r) i.g r i.b) = i.other r) :
    level (i.zoom r) i.g r i.b = i.other r 0*√(1-i.a^2)+i.other r 1*(-i.a) := by
  rw [level,← on_circle (i.zoom r) (i.marker.edge r hr),← Q.inner_map_map]
  change ⟪Q (hub (i.zoom r) i.g r i.b),Q (i.mark r)⟫ = _
  rw [hq,ha,dot,Matrix.vec3_dotProduct]
  change _ + i.other r 2*0 = _
  rw [mul_zero,add_zero]
  rfl

theorem measure_right (i : Input C D) (r : ℝ) (ha : i.a ≤ 1/10000) :
    level (i.zoom r) i.g r i.c = i.target r 0*√(1-i.a^2)+i.target r 1*i.a := by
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
