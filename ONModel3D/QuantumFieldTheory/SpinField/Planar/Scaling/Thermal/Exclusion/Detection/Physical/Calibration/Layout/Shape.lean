module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Valid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place the interior hole around the closed disk and the annular
centers beyond its collar, with fixed margins at every parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Set Metric
open Equator.Loop.Time.Lower.Frame (Halo)
open Equator.Loop.Time.Lower.Contact (openSquare openSquare_open squareUnion squareUnion_open squareUnion_window)
open Planar.Recovery.Plane.Contact (closure_squareUnion_subset squareUnion_mono)
open scoped Classical

variable {a t : ℝ} (ha : 0 < a)

theorem axis {x : ℂ} {b : ℝ} : x ∈ openSquare 0 b ↔ |x.re| < b ∧ |x.im| < b := by
  simp only [openSquare,mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero]

theorem axis_le {b c : ℝ} (h : b ≤ c) : openSquare 0 b ⊆ openSquare 0 c :=
  fun _ hx => axis.mpr ⟨(axis.mp hx).1.trans_le h,(axis.mp hx).2.trans_le h⟩

theorem axis_closed {b c : ℝ} (h : b < c) : closure (openSquare 0 b) ⊆ openSquare 0 c := by
  simpa only [squareUnion,Finset.mem_singleton,iUnion_iUnion_eq_left] using
    closure_squareUnion_subset {0} h

theorem axis_bound {b : ℝ} {x : ℂ} (hx : x ∈ openSquare 0 b) : ‖x‖ ≤ 2*b := by
  have h := axis.mp hx
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [h.1,h.2])

theorem axis_small {b : ℝ} : Bornology.IsBounded (openSquare 0 b) := by
  simpa only [squareUnion,Finset.mem_singleton,iUnion_iUnion_eq_left] using
    (squareUnion_window ({0} : Finset ℂ) b).bounded

theorem shift {b c : ℝ} {x y : ℂ} (hx : x ∈ openSquare 0 b) (hy : x ∈ openSquare y c) :
    y ∈ openSquare 0 (b+c) := by
  have h := axis.mp hx
  have h' : |x.re-y.re| < c ∧ |x.im-y.im| < c := hy
  refine axis.mpr ⟨?_,?_⟩
  · have h₁ := abs_lt.mp h.1
    have h₂ := abs_lt.mp h'.1
    rw [abs_lt]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have h₁ := abs_lt.mp h.2
  have h₂ := abs_lt.mp h'.2
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

def innerHalo : Halo := ⟨{0},7*a/8,div_pos (mul_pos (by norm_num) ha) (by norm_num)⟩
def outerHalo : Halo := ⟨{0},2*a,mul_pos (by norm_num) ha⟩
def border (s : Finset ℂ) : Halo := ⟨s,a/32,div_pos ha (by norm_num)⟩

theorem inner_contains (ht : t ∈ Ioo (0:ℝ) 1) :
    closedBall (0:ℂ) a ⊆ (innerHalo ha).hole t := by
  have h : a < (3/2-t/4)*(7*a/8) := by
    nlinarith only [ha, mul_lt_mul_of_pos_right ht.2 ha]
  intro x hx
  have hx' := (dist_zero_right x).symm.trans_le (mem_closedBall.mp hx)
  refine mem_iUnion₂.mpr ⟨0,Finset.mem_singleton_self _,axis.mpr ?_⟩
  exact ⟨(Complex.abs_re_le_norm x).trans_lt (hx'.trans_lt h),
    (Complex.abs_im_le_norm x).trans_lt (hx'.trans_lt h)⟩

theorem inner_margin (ht : t ∈ Ioo (0:ℝ) 1) :
    closure ((innerHalo ha).outer t) ⊆ openSquare 0 (2*(7*a/8)) := by
  simpa only [innerHalo,squareUnion,Finset.mem_singleton,iUnion_iUnion_eq_left] using
    ((innerHalo ha).bounds ht).2.2

theorem outer_contains (ht : t ∈ Ioo (0:ℝ) 1) :
    closure (openSquare 0 (2*a)) ⊆ (outerHalo ha).outer t := by
  have h := (outerHalo ha).bounds ht
  have h' : closure (openSquare 0 (2*a)) ⊆ (outerHalo ha).hole t := by
    simpa only [outerHalo,squareUnion,Finset.mem_singleton,iUnion_iUnion_eq_left] using h.1
  exact h'.trans (subset_closure.trans h.2.1)

theorem outer_limit (ht : t ∈ Ioo (0:ℝ) 1) :
    (outerHalo ha).outer t ⊆ closedBall 0 (8*a) := by
  have h : closure ((outerHalo ha).outer t) ⊆ openSquare 0 (2*(2*a)) := by
    simpa only [outerHalo,squareUnion,Finset.mem_singleton,iUnion_iUnion_eq_left] using
      ((outerHalo ha).bounds ht).2.2
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (axis_bound (h (subset_closure hx))).trans (by linarith)

theorem border_away {s : Finset ℂ} {b c : ℝ}
    (hs : ∀ z ∈ s, z ∉ openSquare 0 b) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : c + 2*(a/32) ≤ b) :
    Disjoint (openSquare 0 c) (closure ((border ha s).outer t)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h := ((border ha s).bounds ht).2.2 hy
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp h
  exact hs z hz (axis_le hd (shift hx hzx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
