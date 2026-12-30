module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sums of copies under a later wall. Every copy may first be predicted
from its own wall, and two successive sums form one sum over a larger
grid. The mean pays the number of copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory StatisticalMechanics
open Critical Stress.Fixed Stress.Fixed.Construction
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {H : ℝ} {r R t n : ℕ} {F X Y : Ω → ℝ}

/-- A shifted cube of a grid lies in a larger cube. -/
theorem grid_cube {e : Site} (he : e ∈ box n) {s : ℕ} (h : t*n+s ≤ R) :
    StatisticalMechanics.move (t • e) (box s) ⊆ box R := by
  intro x hx
  rw [mem_box_norm]
  have h₁ := (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box ..).mp hx
  have h₂ := mem_box_norm.mp (grid_box (m := n) (t := t) le_rfl (mem_image_of_mem _ he))
  have h₃ : ‖x‖ ≤ ‖x-t • e‖+‖t • e‖ := by simpa using norm_add_le (x-t • e) (t • e)
  have h₄ : ((t*n+s:ℕ):ℝ) ≤ R := Nat.cast_le.mpr h
  push_cast at h₄ h₂
  linarith only [h₁,h₂,h₃,h₄]

/-- Each copy may be predicted from its own wall first. -/
theorem gather_wall {β : ℕ} (hX : IsBoundedObservable X) (hβ : 0 < β) (h : t*n+β ≤ R) :
    fromWall R (gather t n (fromWall β X)) = fromWall R (gather t n X) := by
  have hG : IsBoundedObservable (fromWall β X) := hX.gibbsAverage (box (β-1))
  funext σ
  have hsum {Z : Ω → ℝ} (hZ : IsBoundedObservable Z) :
      fromWall R (gather t n Z) σ = ∑ e ∈ box n, gibbsAverage (box (R-1)) (fun τ => Z (θ (t • e) τ)) σ :=
    integral_finsetSum _ fun e _ => (shift_bounded hZ (t • e)).integrable _
  rw [hsum hX,hsum hG]
  refine sum_congr rfl fun e he => ?_
  have h₁ : (fun τ => fromWall β X (θ (t • e) τ)) =
      gibbsAverage (StatisticalMechanics.move (t • e) (box (β-1))) (fun τ => X (θ (t • e) τ)) :=
    gibbsAverage_shift hX.1 (t • e) (box (β-1))
  rw [h₁,gibbsAverage_tower (grid_cube he (by omega)) (shift_bounded hX _)]

/-- Two sums over nested grids. -/
theorem gather_gather (t n k : ℕ) (X : Ω → ℝ) :
    gather (width n*t) k (gather t n X) = gather t (combine k n) X := by
  funext σ
  simp only [gather,shift_shift]
  rw [← sum_coe_sort (box k),← sum_coe_sort (box (combine k n))]
  simp only [← sum_coe_sort (box n)]
  rw [← Fintype.sum_prod_type (fun z : ↥(box k) × ↥(box n) =>
    X (θ ((width n*t) • z.1.val+t • z.2.val) σ))]
  refine Fintype.sum_equiv (Recovery.Layer.Band.Tree.grid k n) _ _ fun z => ?_
  have he : (Recovery.Layer.Band.Tree.grid k n z).val = width n • z.1.val+z.2.val := rfl
  rw [he,smul_add,smul_smul,Nat.mul_comm]

theorem mean_gather (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ r) (hF : IsBoundedObservable F)
    (hs : DependsOn F (box r : Set Site)) (h : t*n+4*r ≤ 4*R) :
    size 1 R (gather t n F) ≤ (box n).card*(H*size 1 r F) := by
  rw [size_one (gather_bounded t n hF),size_one hF]
  have hi (e : Site) : Integrable (fun σ => |F (θ (t • e) σ)|) (freeCube R).toMeasure :=
    ((shift_bounded hF _).integrable _).abs
  refine (integral_mono ((gather_bounded t n hF).integrable _).abs
    (integrable_finsetSum _ fun e _ => hi e) fun σ => gather_abs t n F σ).trans ?_
  rw [integral_finsetSum _ fun e _ => hi e]
  refine (sum_le_card_nsmul _ _ _ fun e he =>
    Selection.Speed.Depth.Chain.finite_one hH hp hr hF hs (grid_cube he h)).trans_eq ?_
  rw [nsmul_eq_mul]

/-- The mean after the next wall is charged with the prediction of one
copy at a radius much larger than its support. -/
theorem mean_next (hH : 0 < H) (hp : Pin H) {β : ℕ} (hβ : 1 ≤ β) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box β : Set Site)) (h : t*n+β ≤ R) :
    size 1 R (fromWall R (gather t n X)) ≤ (box n).card*(H*prediction X β) := by
  have hG : IsBoundedObservable (fromWall β X) := hX.gibbsAverage (box (β-1))
  have hs' : DependsOn (fromWall β X) (box β : Set Site) :=
    (wall_dependsOn hβ hX.1 hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hR : 0 < R := by omega
  rw [← gather_wall hX hβ h]
  refine (size_wall hR le_rfl (gather_bounded t n hG) 0).trans ?_
  refine (mean_gather hH hp hβ hG hs' (by omega)).trans_eq ?_
  rw [size_one hG,prediction_eq_gibbsAverage hX.1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
