module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Sink.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Sink.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The six-point exchange with a common finite sink. The
one-visit coefficient in the product is retained in its translated
form for the subsequent averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open Collision (State)
open ResidencePower
open Bridge Bridge.Arm Dipole
open Qualification (amplitude)
open Return.Label (center fourPoint_neg origin_triangle)

variable {ν : State} {C : ℝ} {r R D : ℕ} {x y b : Site}

private theorem reverse (hν : Active ν) (x y b : Site) :
    fourPoint ν y y x b = fourPoint ν 0 0 (y-x) (y-b) := by
  rw [center hν y x b, ← fourPoint_neg hν (x-y) (b-y), neg_sub, neg_sub]

private theorem translated (hν : Active ν) (x y b : Site) :
    fourPoint ν y y x b = background ν (y-b) 0 (y-x) * twoPoint ν (y-b) := by
  rw [reverse hν, background]
  exact (div_mul_cancel₀ _ (hν.twoPoint_pos (y-b)).ne').symm

private theorem nonneg (hν : Active ν) (b x : Site) :
    0 ≤ background ν b 0 x :=
  div_nonneg (hν.H_nonneg 0 x b) (hν.twoPoint_pos b).le

/-- Keep the outer endpoint finite throughout the moment comparison. -/
theorem first_le (hν : Active ν) (h : Bounds ν r R C) (hg : 2 * extent D * r ≤ R)
    (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R) (hx : x ∈ shell D r) :
    first ν b x ≤ C * background ν (x-b) 0 x := by
  have hg' := h.ratio b (remote hb).1 (x-b) (shift hg hb hx).2
  have he : visitMoment ν x b = fourPoint ν x x 0 b := by
    simp only [visitMoment, fourPoint, sq]
  have hp := nonneg hν (x-b) x
  rw [first, he, translated hν, sub_zero]
  change background ν (x-b) 0 x * twoPoint ν (x-b) / twoPoint ν b / 2 ≤ _
  refine (half_le_self (div_nonneg (mul_nonneg hp (hν.twoPoint_pos (x-b)).le)
    (hν.twoPoint_pos b).le)).trans ?_
  rw [div_le_iff₀ (hν.twoPoint_pos b)]
  exact (mul_le_mul_of_nonneg_left hg' hp).trans_eq (by ring)

private theorem fixed (hν : Active ν) (h : Bounds ν r R C)
    (hg : 2 * extent D * r ≤ R) (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R)
    (hx : x ∈ near r) (hy : y ∈ far D r) (hd : twoPoint ν (y-x) ≤ twoPoint ν x) :
    fourPoint ν y 0 x x ≤ 2 * C * amplitude ν r * twoPoint ν x := by
  have hx' : x ∈ shell D r := Finset.mem_union_left _ hx
  obtain ⟨h₁, h₂⟩ := shift hg hb hx'
  have hy' : (r:ℝ) ≤ ‖x-y‖ := by
    rw [← neg_sub y x, norm_neg]
    exact Long.Outward.norm_of_coord ((Nat.le_add_left _ _).trans (cross hx hy).1)
  have hp := hν.twoPoint_pos (x-b)
  have hd' : twoPoint ν (x-y) ≤ twoPoint ν x := by
    rwa [← neg_sub y x, hν.twoPoint_neg]
  rw [fourPoint_swap, reverse hν, sub_zero]
  apply le_of_mul_le_mul_right _ hp
  refine (origin_triangle hν (x-y) x (x-b)).trans ?_
  have hu := h.leg (x-b) h₁ h₂ (x-y) hy'
  have hv := h.leg (x-b) h₁ h₂ x (Long.Outward.norm_of_coord (shell_le hx'))
  refine (add_le_add (mul_le_mul_of_nonneg_right hu (hν.twoPoint_pos x).le)
    (mul_le_mul hv hd' (hν.twoPoint_pos _).le ((hν.H_nonneg 0 x (x-b)).trans hv))).trans_eq ?_
  ring

private theorem six (hν : Active ν) (b x y : Site) :
    Charge.kernel ν (y-x) *
      (twoPoint ν x * twoPoint ν (y-b) - twoPoint ν b * twoPoint ν (y-x)) ≤
      twoPoint ν (y-x) * mixed ν y x 0 b +
        fourPoint ν y 0 x x * fourPoint ν y y x b := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (hν.kernel_pos _).le)
    (Return.Patch.six_point hν 0 b x y)
  rw [fourPoint_comm_left, fourPoint_comm_right]
  have hh := hν
  obtain ⟨β, hβ, rfl⟩ := hh
  have h := fourPoint_determinant hβ.1.le 0 y b x
  change |twoPoint (XY.freeState β) (x-0) * twoPoint (XY.freeState β) (b-y) - twoPoint (XY.freeState β) (b-0) * twoPoint (XY.freeState β) (x-y)| ≤ _ at h
  rw [sub_zero, sub_zero, ← neg_sub y x, ← neg_sub y b, hν.twoPoint_neg,
    hν.twoPoint_neg] at h
  exact (le_abs_self _).trans h

private theorem mixed_le (hν : Active ν) (b x y : Site) :
    mixed ν y x 0 b ≤
      (4 * max 0 (second ν b x y) + 2 * Charge.kernel ν (y-x)) * twoPoint ν b := by
  have he : fourPoint ν y y x x = Charge.kernel ν (y-x) := by
    rw [← hν.integral_kernel]
    simp only [fourPoint, sq, div_mul_div_comm]
  have ht : mixed ν y x 0 b / spinTwoPoint ν b / 4 - Charge.kernel ν (y-x) / 2 ≤
      max 0 (second ν b x y) := by
    rw [← he, second]
    exact le_max_right ..
  rw [← div_le_iff₀ (hν.twoPoint_pos b)]
  change mixed ν y x 0 b / spinTwoPoint ν b ≤ _
  linarith only [ht]

private theorem cancel {k t d g a e H J u v : ℝ}
    (h : k * (g * a - e * d) ≤ d * J + H * (v * a))
    (hf : H ≤ 2 * u * g) (hj : J ≤ (4 * t + 2 * k) * e)
    (hd : 8 * d * e ≤ g * a) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hd' : 0 ≤ d) (hg : 0 < g) (ha : 0 < a) (hv : 0 ≤ v) :
    k ≤ 2 * t + 4 * u * v := by
  have h₁ := mul_le_mul_of_nonneg_left hj hd'
  have h₂ := mul_le_mul_of_nonneg_right hf (mul_nonneg hv ha.le)
  have h₃ := mul_le_mul_of_nonneg_left hd hk
  have h₄ := mul_le_mul_of_nonneg_left hd ht
  apply le_of_mul_le_mul_right _ (mul_pos hg ha)
  linarith only [h, h₁, h₂, h₃, h₄, mul_nonneg hk (mul_pos hg ha).le,
    mul_nonneg ht (mul_pos hg ha).le]

/-- Either the connected second moment is large, or the translated
one-visit coefficient directly pays for the product term. -/
theorem exchange (hν : Active ν) (hC : 0 < C) (h : Bounds ν r R C)
    (hg : 2 * extent D * r ≤ R) (hb : b ∈ Encounter.cube (fun _ => 10*(R:ℤ)) R)
    (hx : x ∈ near r) (hy : y ∈ far D r)
    (hd : (8*C+1) * twoPoint ν (y-x) ≤ twoPoint ν x) :
    Charge.kernel ν (y-x) ≤ 2 * max 0 (second ν b x y) +
      4 * (C * amplitude ν r) * background ν (y-b) 0 (y-x) := by
  have ht := (shift hg hb (Finset.mem_union_right _ hy)).1
  have he := h.ratio (y-b) ht _ (remote hb).2
  have hs := six hν b x y
  rw [translated hν x y b] at hs
  have hp := (hν.twoPoint_pos (y-x)).le
  have hd' : twoPoint ν (y-x) ≤ twoPoint ν x :=
    (le_mul_of_one_le_left hp (le_add_of_nonneg_left (by positivity))).trans hd
  refine cancel hs ?_ (mixed_le hν b x y) ?_ (hν.kernel_pos _).le (le_max_left ..)
    hp (hν.twoPoint_pos _) (hν.twoPoint_pos _) (nonneg hν _ _)
  · rw [← mul_assoc 2]
    exact fixed hν h hg hb hx hy hd'
  · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*twoPoint ν (y-x))).trans ?_
    have hu : 8*C * twoPoint ν (y-x) ≤ twoPoint ν x :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp).trans hd
    exact le_trans (le_of_eq (by ring :
      8 * twoPoint ν (y-x) * (C * twoPoint ν (y-b)) =
        8*C * twoPoint ν (y-x) * twoPoint ν (y-b)))
      (mul_le_mul_of_nonneg_right hu (hν.twoPoint_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink
end
