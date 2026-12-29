module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A round frame records a lattice placement and the disk radius.
The signed radial distance controls changes along a bond and bounds
the spatial extent of the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Prior Prior.Square
open Plane (place)

structure Frame where
  ω : Circle × ℂ
  r : ℝ
  hr : 0 ≤ r

namespace Frame

variable (F : Frame) {p : QFTModel.ONModel3D.Site}

/-- The diameter of the disk. -/
def size : ℝ := 2 * F.r

/-- Signed distance to the circle at a planar site. -/
def u (i : Sweep.Site) : ℝ := ‖position F.ω i‖ - F.r

/-- Signed distance to the circle at the projection of a site. -/
def v (p : QFTModel.ONModel3D.Site) : ℝ := F.u (below p)

theorem size_nonneg : 0 ≤ F.size := mul_nonneg zero_le_two F.hr

@[simp] theorem v_place (a : Sweep.Site) : F.v (place a) = F.u a := by rw [v, below_place]

theorem v_sub (p q : QFTModel.ONModel3D.Site) :
    |F.v p - F.v q| ≤ ‖position F.ω (below p) - position F.ω (below q)‖ := by
  rw [v,v,u,u,sub_sub_sub_cancel_right]
  exact abs_norm_sub_norm_le _ _

theorem v_lipschitz (p q : QFTModel.ONModel3D.Site) : |F.v p - F.v q| ≤ 2 * ‖p - q‖ :=
  (F.v_sub p q).trans (position_le _ _ _)

theorem depth (p : QFTModel.ONModel3D.Site) : -F.size ≤ 2 * F.v p := by
  rw [size,v,u]
  linarith only [norm_nonneg (position F.ω (below p))]

def grow {e : ℝ} (he : 0 ≤ e) : Frame := ⟨F.ω,F.r+e,add_nonneg F.hr he⟩

theorem grow_u {e : ℝ} (he : 0 ≤ e) (i : Sweep.Site) : (F.grow he).u i = F.u i - e := by
  rw [grow,u,u,sub_add_eq_sub_sub]

theorem grow_size {e : ℝ} (he : 0 ≤ e) : (F.grow he).size = F.size + 2 * e := by
  rw [grow,size,size,mul_add]

/-- A bound for the sites near the circle. -/
def extent (m : ℝ) : ℝ := F.r + ‖F.ω.2‖ + 2 * m

theorem norm_le_extent {m : ℝ} (h : |F.v p| ≤ m) (h₀ : |(p 0 : ℝ)| ≤ m) : ‖p‖ ≤ F.extent m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans h
  have hms : m ≤ F.extent m := by unfold extent; linarith only [F.hr,norm_nonneg F.ω.2,hm]
  have he := norm_sub_le (embed (below p) + F.ω.2) F.ω.2
  rw [add_sub_cancel_right,← show ‖position F.ω (below p)‖ = ‖embed (below p) + F.ω.2‖ from
    LinearIsometryEquiv.norm_map _ _] at he
  have hs : ‖embed (below p)‖ ≤ F.extent m := by
    have hv := (abs_le.mp h).2
    rw [v,u] at hv
    unfold extent
    linarith only [he,hv,hm]
  refine (pi_norm_le_iff_of_nonneg (hm.trans hms)).mpr fun k => ?_
  rw [Int.norm_eq_abs]
  fin_cases k
  · exact h₀.trans hms
  · exact (coordinate_le (below p) 0).trans hs
  · exact (coordinate_le (below p) 1).trans hs

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound.Round
end
