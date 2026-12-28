module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Field

/-! # Separation of the contributing root cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology ContDiff

variable {F : Difference.Tensor}

open Discrete.Cover.Interpolation (point_sub point_norm)

variable {w : ℝ}

def active (M m : ℕ) (x : Fin n → Site) : Finset Site :=
  (box M).filter fun y => ∀ i, y - x i ∉ box (2*m)

theorem active_subset (M m : ℕ) (x : Fin n → Site) : active M m x ⊆ box M :=
  Finset.filter_subset _ _

theorem marked_norm (a : Spacing) (p : Layout m H M x) (i : Fin n) :
    ‖point a (x i)‖ ≤ a.val * M := by
  rw [point_norm]
  exact mul_le_mul_of_nonneg_left ((mem_box_norm.mp (p.center i)).trans
    (Nat.cast_le.mpr (Nat.div_le_self M 4))) a.property.le

theorem active_far (a : Spacing) (hw : 128*w ≤ a.val*m)
    (hy : y ∈ active M m x) (i : Fin n) : 101*w < ‖point a (x i) - point a y‖ := by
  have h := (Finset.mem_filter.mp hy).2 i
  rw [mem_box_norm,not_le,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [point_sub,norm_sub_rev]
  linarith only [mul_lt_mul_of_pos_left h a.property,hw,
    mul_nonneg a.property.le (Nat.cast_nonneg (α := ℝ) m)]

theorem marked_apart (p : Layout m H M x) (i j : Fin n) (hij : i ≠ j) :
    (m : ℝ) ≤ ‖x i-x j‖ := by
  rw [← dist_eq_norm]
  refine le_trans ?_ (p.apart i j hij).le
  exact_mod_cast (show m ≤ 4*H by have := p.room; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
