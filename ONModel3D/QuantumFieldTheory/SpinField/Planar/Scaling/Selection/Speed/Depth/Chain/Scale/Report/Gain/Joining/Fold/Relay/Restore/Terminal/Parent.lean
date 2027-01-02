module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Diameter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unshifted parent lattice and the displaced child lattice use the same physical point up to the two rounding errors and the prescribed child offset. -/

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
open Layout (point)
open Stress (position)
variable {v : Point 2}

def parent (m : ℕ) (r : Spacing) : Spacing :=
  ⟨r.val / width m,div_pos r.property (Nat.cast_pos.mpr (width_pos _))⟩

theorem mesh_parent (m : ℕ) (r : Spacing) :
    (Layout.mesh (parent m r)).val = (width m:ℝ) * (Layout.mesh r).val := by
  rw [Layout.mesh,Layout.mesh,parent]
  dsimp only
  rw [inv_div,div_eq_mul_inv]

theorem round_dist (m : ℕ) (r : Spacing) (v : Point 2) :
    ‖Collision.cell (Layout.mesh r) v - width m • point 0 (parent m r) v‖ ≤
      1+(width m:ℝ) := by
  let u := Collision.cell (Layout.mesh (parent m r)) v
  have he : position (Layout.mesh r) (width m • u) = position (Layout.mesh (parent m r)) u := by
    funext i
    simp only [position,mesh_parent,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
      Int.cast_mul,Int.cast_natCast]
    ring
  rw [point,zero_add]
  apply le_of_mul_le_mul_left _ (Layout.mesh r).property
  rw [← TreeJet.Layout.position_dist,show width m • Collision.cell (Layout.mesh (parent m r)) v =
    width m • u from rfl,he]
  refine (dist_triangle _ v _).trans ((add_le_add (Collision.rounded_dist ..)
    ((dist_comm ..).trans_le (Collision.rounded_dist ..))).trans_eq ?_)
  rw [mesh_parent,mul_add,mul_one,mul_comm (Layout.mesh r).val]

theorem parent_dist (hp : ‖p‖ ≤ width m) (r : Spacing) (v : Point 2) :
    ‖point p r v - width m • point 0 (parent m r) v‖ ≤ 3*(width m:ℝ) := by
  rw [point,add_sub_assoc]
  refine (norm_add_le ..).trans ((add_le_add hp (round_dist ..)).trans ?_)
  linarith only [show (1:ℝ) ≤ width m from Nat.one_le_cast.mpr (width_pos m)]

theorem center_parent (L m : ℕ) (x : Site) :
    center 0 (combine m L) x = center 0 L (width m • x) := by
  rw [center,center,width_combine,mul_smul]

theorem parent_height (m : ℕ) (τ r : Spacing) :
    width m * Layout.height τ (parent m r) ≤ Layout.height τ r ∧
    Layout.height τ r < width m * (Layout.height τ (parent m r)+1) := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have h₁ := Layout.height_le τ (parent m r)
  have h₂ := Layout.le_height τ (parent m r)
  rw [parent,← mul_div_assoc] at h₁ h₂
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hw).mp h₁
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  exact (Layout.height_le τ r).trans_lt ((div_lt_iff₀ hw).mp h₂)

theorem parent_error (hm : 1 < width m)
    (hq : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2) :
    |q.val⁻¹ / width (combine m L) - (Layout.height τ (parent m r):ℝ)| ≤ 2 := by
  let D := Layout.height τ (parent m r)
  have hw : 2 ≤ (width m:ℝ) := by exact_mod_cast (show 2 ≤ width m from hm)
  obtain ⟨hl,hu⟩ := parent_height m τ r
  have h₁ : (width m:ℝ)*D ≤ Layout.height τ r := by exact_mod_cast hl
  have h₂ : (Layout.height τ r:ℝ) ≤ width m*((D:ℝ)+1) := by exact_mod_cast hu.le
  rw [width_combine,Nat.cast_mul,← div_div]
  have hw' : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  change |q.val⁻¹ / width L / width m - (D:ℝ)| ≤ 2
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hw']
    linarith only [(abs_le.mp hq).1,hw,h₁]
  · rw [sub_le_iff_le_add,div_le_iff₀ hw']
    linarith only [(abs_le.mp hq).2,hw,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
