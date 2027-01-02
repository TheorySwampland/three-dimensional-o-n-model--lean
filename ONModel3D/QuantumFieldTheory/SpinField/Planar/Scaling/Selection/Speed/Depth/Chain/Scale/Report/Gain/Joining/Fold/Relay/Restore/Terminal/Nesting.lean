module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reveal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Both the child marker and all private inputs to the parent marker lie in the protected center of the child's reporting ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open Recovery.Layer.Band.Tree (combine width_combine)
open QFTInfra.Foundation (Point radius)
open Layout (point mesh)
open Stress (position)
variable {v : Point 2}

variable {A : Type} [Fintype A] {T : Channel (width m) A}
local notation "inside" => TreeJet.Layout.inner m (j^N) d p

theorem center_mem (h : Layout.Placed m N j d p) : p ∈ inside :=
  h.room.within (by rw [sub_self,norm_zero]; positivity)

theorem point_mem (h : Layout.Placed m N j d p) : p ∈ Layout.domain m j :=
  h.window (Layout.nested (center_mem h))

theorem point_near (h : Layout.Placed m N j d p) (A : Type) [Fintype A] :
    (Expense.pointKernel A ⟨p,point_mem h⟩).Uses ↑inside :=
  (Expense.point_uses A _).mono (Set.singleton_subset_iff.mpr (center_mem h))

theorem child_near (h : Layout.Placed m N j d p) (hc : Meet.Mixing.Interior T)
    (hd : 320 * width m ≤ d) (hx : ‖p - width m • x‖ ≤ 3*(width m:ℝ)) :
    TreeJet.Entry.support T (0,{x}) ⊆ inside := by
  intro y hy
  change y ∈ T.support {x} at hy
  obtain ⟨q,hq,hw⟩ := mem_biUnion.mp hy
  obtain rfl := mem_singleton.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  have hr := mem_box_norm.mp (Meet.Terminal.cell hc ⟨u,hu⟩).property
  change ‖u‖ ≤ (m:ℝ) at hr
  have hm : (m:ℝ) ≤ width m := Nat.cast_le.mpr (by unfold width; omega)
  have hd' : 320*(width m:ℝ) ≤ d := by exact_mod_cast hd
  apply h.room.within
  rw [norm_sub_rev,← sub_sub]
  exact (norm_sub_le ..).trans (by linarith only [hr,hx,hm,hd',Nat.cast_nonneg (α := ℝ) m])

theorem parent_mem (h : Layout.Placed m N j d p) (hc : Meet.Mixing.Interior T)
    (hd : 320 * width m ≤ d) (hx : ‖p - width m • x‖ ≤ 3*(width m:ℝ)) :
    TreeJet.Entry.support T (0,{x}) ⊆ Layout.domain m j :=
  h.fits (child_near h hc hd hx)

theorem parent_near (h : Layout.Placed m N j d p) (hc : Meet.Mixing.Interior T)
    (hd : 320 * width m ≤ d) (hx : ‖p - width m • x‖ ≤ 3*(width m:ℝ)) :
    (TreeJet.Entry.sample T _ (parent_mem h hc hd hx)).Uses ↑inside :=
  (TreeJet.Entry.sample_uses _).mono (coe_subset.mpr (child_near h hc hd hx))

theorem centers (L : ℕ) (hx : ‖p - width m • x‖ ≤ 3*(width m:ℝ)) :
    dist (center 0 L p) (center 0 (combine m L) x) ≤ 3*(width m:ℝ)*width L := by
  rw [center_parent,Block.center_dist,mul_comm (3*(width m:ℝ))]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem near_parent (hm : 1 < width m)
    (hy : dist (center 0 L p) y ≤ 10*(width L:ℝ))
    (hx : ‖p - width m • x‖ ≤ 3*(width m:ℝ)) :
    y - center 0 (combine m L) x ∈ box (10*width (combine m L)) := by
  rw [mem_box_norm,← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat,width_combine,Nat.cast_mul]
  have hm' : 2 ≤ (width m:ℝ) := by exact_mod_cast (show 2 ≤ width m from hm)
  exact (dist_triangle _ (center 0 L p) _).trans ((add_le_add ((dist_comm ..).trans_le hy)
    (centers L hx)).trans (by
      linarith only [mul_le_mul_of_nonneg_right hm'
        (Nat.cast_nonneg (α := ℝ) (width L)),Nat.cast_nonneg (α := ℝ) (width L)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
