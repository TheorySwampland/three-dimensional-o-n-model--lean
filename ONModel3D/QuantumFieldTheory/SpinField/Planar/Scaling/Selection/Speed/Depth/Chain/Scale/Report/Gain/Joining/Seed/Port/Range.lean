module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All child readings fit inside the inner half of the active
window. A larger window at the same site also contains the entire
raw restriction needed by the mask projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Block (width tile region index)
open Recovery.Layer.Band.Tree (child combine le_combine)
variable {m L t R s : ℕ} {D : Layout m} {v j x : Site}

theorem near (h : dist (index 0 L x) j ≤ (t:ℝ)) :
    dist (Shield.Lattice.axis 1 j) (loc m L 0 x) ≤ (t:ℝ)+1 := by
  have he := locate (m := m) (ℓ := L) (N := 0) x 0
  rw [centerAt,size_self,Layout.radius] at he
  rw [dist_comm]
  refine (dist_triangle _ (Shield.Lattice.axis 1 (index 0 L x)) _).trans ?_
  rw [axis_dist one_pos,one_mul]
  linarith only [he,h]

theorem room {σ : Shield.Layer.Sensor D} (g : Scene D L 0 t s (Shield.Lattice.axis 1 (width m • v)) σ)
    (ht : combine R m + 2 ≤ t) :
    Fits (canvas L (combine R m)) D.region (translation m L v) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
  have hi := Block.mem_tile.mp (move_tile.mpr hxy :
    translation m L v + x ∈ tile 0 L (width m • v + y))
  apply g.inside
  refine (near (t := combine R m + 1) ?_).trans ?_
  · rw [hi,dist_eq_norm,add_sub_cancel_left]
    exact Critical.mem_box_norm.mp hy
  rw [← Nat.cast_succ]
  exact (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

theorem inner (a : ↥(box m)) (h : j ∈ Trace.window (t/3+1+7) (child m v a))
    : dist j (width m • v) ≤ ((t/3+1+7+m:ℕ):ℝ) := by
  have hd := mem_move_box.mp h
  have ha : dist (child m v a) (width m • v) ≤ m := by
    rw [child,dist_eq_norm,add_sub_cancel_left]
    exact Critical.mem_box_norm.mp a.property
  rw [Nat.cast_add]
  exact (dist_triangle j (child m v a) _).trans (add_le_add hd ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
