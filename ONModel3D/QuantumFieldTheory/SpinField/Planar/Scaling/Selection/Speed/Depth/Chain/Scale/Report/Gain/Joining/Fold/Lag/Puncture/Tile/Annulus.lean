module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control a boundary layer at any nonnegative physical radius, including a hole smaller than the layer itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open scoped Topology Classical symmDiff

variable {S : Finset Site} {a v R r δ : ℝ} {x y z : Point 2} {i j : Site}

open Letter.Period.Magnetic.Recovery.Local.Grid (annulus)

def band (z : Point 2) (r v : ℝ) := {x | |‖x-z‖-r| ≤ v}

theorem band_le (z : Point 2) (hv : 0 < v) (hr : r ≤ R) (hR : v ≤ R) :
    MeasureTheory.volume (band z r v) ≤ ENNReal.ofReal ((8*R^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*v) := by
  have he : max r v ≤ R := max_le hr hR
  have hm := le_max_right r v
  have hh : 0 ≤ Letter.Period.Magnetic.Recovery.Local.Grid.unit := measureReal_nonneg
  refine le_trans (measure_mono ?_) ((annulus z hv hm).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    rw [Set.mem_sdiff,Metric.mem_closedBall,Metric.mem_ball,dist_eq_norm,not_lt]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |‖x-z‖-r| ≤ v from hx)
    constructor
    · linarith only [h₂,le_max_left r v]
    rcases max_choice r v with h | h
    · linarith only [h₁,h]
    rw [h,sub_self]
    exact norm_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv.le.trans hm) he 2) (by norm_num)) hh) hv.le

theorem preserved {A B : ℝ} (hx : x ∉ band z r v)
    (h₁ : ‖x-z‖-r ≤ A-B+v) (h₂ : A-B ≤ ‖x-z‖-r+v) :
    A ≤ B ↔ ‖x-z‖ ≤ r := by
  change ¬ |‖x-z‖-r| ≤ v at hx
  constructor
  · intro ha
    by_contra! h
    exact hx (abs_le.mpr ⟨by linarith only [ha,h,h₁,h₂],by linarith only [ha,h₁]⟩)
  intro ha
  by_contra! h
  exact hx (abs_le.mpr ⟨by linarith only [h,h₂],by linarith only [ha,h,h₁,h₂]⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
