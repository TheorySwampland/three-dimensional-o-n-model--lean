module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Horizon
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay for the initial cap with cubic volume also when the inversion radius is below the price grid spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

open Recovery.Layer.Band.Tree (width_combine)

def span (m : ℕ) : ℝ := 480*(2*(m:ℝ)+3)

theorem height (h : n ≤ 96 * width N) (m R : ℕ) :
    (Kelvin.size m R N).val * n ≤ span m * ((R:ℝ)+1) := by
  have hn : (width N:ℝ)⁻¹ * n ≤ 96 := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (width_pos N)),mul_comm]
    exact_mod_cast h
  let d := Square.size (m+R+1)
  have hw : Inversion.ratio m d ≤ width d := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (width_pos _)))
  have hp : 0 < Inversion.ratio m d := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos _)))
    (Nat.cast_pos.mpr (width_pos _))
  change ((width N:ℝ)⁻¹ * Inversion.ratio m d) * n ≤ _
  rw [mul_right_comm]
  refine (mul_le_mul hn hw hp.le (by norm_num)).trans ?_
  rw [show d = Square.size (m+R+1) from rfl,Square.size,width_combine,show width 2 = 5 by decide,span]
  unfold width
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) R,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) R)]

theorem volume_bound (hn : 0 < n) (hw : n ≤ 96 * width N) (L : ℝ) (hL : 1 ≤ L) (m R : ℕ) :
    ((L * (Kelvin.size m R N).val) / min (1/(n:ℝ)) (Kelvin.size m R N).val)^3 ≤
      (L * span m)^3 * Energy.volume R := by
  have hs : 0 < (Kelvin.size m R N).val := (Kelvin.size m R N).property
  have h₁ : 0 < L := zero_lt_one.trans_le hL
  rw [Energy.volume,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h₁.le
  rcases le_total (1/(n:ℝ)) (Kelvin.size m R N).val with h|h
  · rw [min_eq_left h,one_div,div_inv_eq_mul]
    exact height hw m R
  rw [min_eq_right h,div_self hs.ne']
  exact one_le_mul_of_one_le_of_one_le (by unfold span; linarith only [Nat.cast_nonneg (α := ℝ) m])
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
