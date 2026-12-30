module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Annulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! All circles at the pole stay within a fixed annulus.
Moving the cap radius outwards increases the thickness strictly
faster than the orbit can move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

def length (z : ℝ × ℝ) := orbit z * thickness (Loop.Ratio.radius z)

def interval := Icc (2/5:ℝ) (11/5)

theorem interval_in : interval ⊆ Ioo (0:ℝ) π := fun _ h =>
  ⟨by linarith only [h.1],by linarith only [h.2,pi_gt_three]⟩

theorem radius_bounds (ht : t ∈ interval) :
    radius t ∈ Icc (2/5:ℝ) (26/5) := by
  have h := interval_in ht
  have hu := pow_le_pow_left₀ (half_pos h.1).le
    (show t/2 ≤ 11/10 by linarith only [ht.2]) 2
  have hc : 39/100 ≤ cos (t/2) := by
    linarith only [hu,one_sub_sq_div_two_le_cos (x := t/2)]
  rw [radius]
  constructor
  · linarith only [ht.1,Real.le_tan (half_pos h.1).le
      (show t/2 < π/2 by linarith only [h.2])]
  rw [tan_eq_sin_div_cos,← mul_div_assoc,div_le_iff₀ (by linarith only [hc] : 0 < cos (t/2))]
  linarith only [hc,sin_le_one (t/2)]

theorem lower_angle (hz : z ∈ patch) : z.1-z.2 ∈ interval :=
  Loop.cap_mem hz (by simp)

theorem upper_angle (hz : z ∈ patch) : z.1+z.2 ∈ interval :=
  Loop.cap_mem hz (by simp)

theorem lower_bound (hz : z ∈ patch) : 2/5 ≤ innerRadius z :=
  (radius_bounds (lower_angle hz)).1

theorem upper_bound (hz : z ∈ patch) : outerRadius z ≤ 26/5 :=
  (radius_bounds (upper_angle hz)).2

theorem lower_eq (hz : z ∈ patch) : innerRadius z = orbit z - length z := by
  rw [← (Refined.Table.scales hz).1,mul_sub,mul_one,length]

theorem upper_eq (hz : z ∈ patch) : outerRadius z = orbit z + length z := by
  rw [← (Refined.Table.scales hz).2,mul_add,mul_one,length]

theorem length_pos (hz : z ∈ patch) : 0 < length z :=
  mul_pos (orbit_pos hz) (Physical.gap_one (ratio_mem hz)).pos

theorem length_ge (hz : z ∈ patch) : 2/15 ≤ length z := by
  have hh := ratio_mem hz
  have ht : 1/3 ≤ thickness (Loop.Ratio.radius z) :=
    one_div_le_one_div_of_le (by linarith only [hh.1]) (by linarith only [hh.2])
  have hi := lower_bound hz
  rw [lower_eq hz] at hi
  unfold length
  linarith only [hi,length_pos hz,mul_le_mul_of_nonneg_left ht (orbit_pos hz).le]

theorem lower_strict (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hl : r < s) :
    innerRadius (θ,s) < innerRadius (θ,r) :=
  radius_strict (Refined.Table.angles (z := (θ,s)) ⟨ht,hs⟩).1
    (Refined.Table.angles (z := (θ,r)) ⟨ht,hr⟩).1 (sub_lt_sub_left hl _)

theorem upper_strict (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hl : r < s) :
    outerRadius (θ,r) < outerRadius (θ,s) :=
  radius_strict (Refined.Table.angles (z := (θ,r)) ⟨ht,hr⟩).2
    (Refined.Table.angles (z := (θ,s)) ⟨ht,hs⟩).2 (add_lt_add_right hl _)

theorem expands (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hl : r < s) :
    length (θ,r) + |orbit (θ,r)-orbit (θ,s)| < length (θ,s) := by
  have ha := lower_strict ht hr hs hl
  have hb := upper_strict ht hr hs hl
  have h₁ : (θ,r) ∈ patch := ⟨ht,hr⟩
  have h₂ : (θ,s) ∈ patch := ⟨ht,hs⟩
  rw [lower_eq h₂,lower_eq h₁] at ha
  rw [upper_eq h₁,upper_eq h₂] at hb
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
