module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Zone.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Pay for the initial blocked cells with a cubic volume, uniformly over the physical lattice width and the later spherical resolutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network.Flow
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (width_combine)
open QFTInfra.Foundation (Point)

variable {κ : Type} {H N β : ℕ}

theorem initial_resolution (hβ : 2 ≤ β) (hN : width N = β^3 * width H) :
    resolution H ≤ 96 * width N := by
  rw [resolution,hN]
  exact Nat.mul_le_mul_left 96 (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < β) _))

private theorem physical_ratio (m R : ℕ) :
    Inversion.ratio m (Square.size (m+R+1)) ≤ 15*((R:ℝ)+1) := by
  have hs : width (Square.size (m+R+1)) ≤ width m * (15*(R+1)) := by
    rw [Square.size,width_combine,show width 2 = 5 by decide]
    unfold width
    nlinarith only [Nat.zero_le m,Nat.zero_le R,Nat.zero_le (m*R)]
  rw [Inversion.ratio,inv_mul_le_iff₀ (Nat.cast_pos.mpr (width_pos m))]
  exact_mod_cast hs

private theorem radius_bound (m R N n : ℕ) (h : n ≤ 96 * width N) :
    1 + (Kelvin.size m R N).val * n ≤ 1441*((R:ℝ)+1) := by
  have hu : (width N:ℝ)⁻¹ * n ≤ 96 := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (width_pos N)),mul_comm]
    exact_mod_cast h
  have hr : 0 ≤ Inversion.ratio m (Square.size (m+R+1)) := by
    unfold Inversion.ratio
    positivity
  have ht := mul_le_mul hu (physical_ratio m R) hr (by norm_num)
  change 1 + ((width N:ℝ)⁻¹ * Inversion.ratio m (Square.size (m+R+1))) * n ≤ _
  rw [mul_right_comm]
  linarith only [ht,Nat.cast_nonneg (α := ℝ) R]

theorem pole_volume (F : Frame κ) (U : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ m R N n : ℕ, 0 < n → n ≤ 96 * width N →
      ∀ {c : Point 2} (v : Lens.View F c (Kelvin.size m R N).val),
        ((poleSet v U n).card:ℝ) ≤ C * Energy.volume R := by
  obtain ⟨C,hC,h⟩ := pole_count F U
  refine ⟨C*1441^3,one_le_mul_of_one_le_of_one_le hC (by norm_num),?_⟩
  intro m R N n hn hs c v
  have hr : 0 ≤ 1 + (Kelvin.size m R N).val * n :=
    add_nonneg zero_le_one (mul_nonneg (Kelvin.size m R N).property.le (Nat.cast_nonneg _))
  refine (h v n hn).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (radius_bound m R N n hs) 3) (zero_le_one.trans hC)).trans_eq ?_)
  rw [mul_pow,Energy.volume,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
