module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round a center and its reference distance separately. The Euclidean
position changes by at most two, and the positive scale changes by at most a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

def denominator (m g : ℕ) : ℝ := 64 * g * width m

theorem denominator_large (m : ℕ) (hg : 0 < g) : 64 ≤ denominator m g := by
  have h₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h₂ : (1:ℝ) ≤ width m := by exact_mod_cast (width_pos m)
  unfold denominator
  exact (le_mul_of_one_le_right (by norm_num) h₁).trans
    (le_mul_of_one_le_right (by positivity) h₂)

theorem denominator_pos (m : ℕ) (hg : 0 < g) : 0 < denominator m g :=
  lt_of_lt_of_le (by norm_num) (denominator_large m hg)

theorem floor_center (s : Stencil n) (i : Fin n) (m j : ℕ) :
    radius ((width m:ℝ)^j • s.x i - embed (sites (snap m j s.x) i)) ≤ 2 := by
  have h : ‖(width m:ℝ)^j • s.x i - embed (sites (snap m j s.x) i)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    let t := (width m:ℝ)^j * s.x i k
    change ‖t - (⌊t⌋ : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
    linarith only [Int.lt_floor_add_one t]
  linarith! only [h,Collision.Ring.radius_le_two_norm
    ((width m:ℝ)^j • s.x i - embed (sites (snap m j s.x) i))]

theorem floor_scale (a : Signal.Mark) (hg : 0 < g)
    (hn : (a.2.1 : ℕ) = ⌊D⌋₊) (hD : 2 ≤ D) :
    4 * scale m g a ≤ D ∧ D ≤ (2*denominator m g) * scale m g a := by
  have hd := denominator_pos m hg
  have h₀ : 0 ≤ D := by linarith only [hD]
  have he : denominator m g * scale m g a = (⌊D⌋₊:ℝ) := by
    change denominator m g * ((a.2.1:ℝ) / denominator m g) = _
    rw [hn,mul_div_cancel₀ _ hd.ne']
  have hr : 0 ≤ scale m g a := by unfold scale; positivity
  constructor
  · refine (mul_le_mul_of_nonneg_right ?_ hr).trans (he.trans_le (Nat.floor_le h₀))
    exact le_trans (by norm_num : (4:ℝ) ≤ 64) (denominator_large m hg)
  rw [mul_assoc,he]
  linarith only [Nat.lt_floor_add_one D,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
