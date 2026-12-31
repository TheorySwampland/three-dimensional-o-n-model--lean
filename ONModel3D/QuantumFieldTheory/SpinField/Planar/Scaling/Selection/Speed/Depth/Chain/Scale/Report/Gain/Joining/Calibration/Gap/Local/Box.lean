module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Coordinate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! In an odd parent box the full lattice cube of relative radius
strictly less than one half is an admissible active set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {m q : ℕ} {t r : ℝ} {x : Site}

def radius (m : ℕ) (t : ℝ) := ⌊t * width m⌋₊
def border (m : ℕ) (t : ℝ) := m - radius m t

theorem exact_radius (m : ℕ) (ht₀ : 0 ≤ t) (ht : t < 1/2) : m - border m t = radius m t := by
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hm : radius m t < m+1 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ t * width m)).mpr
    have h := mul_lt_mul_of_pos_right ht hw
    unfold width at h ⊢
    push_cast at h ⊢
    linarith
  unfold border
  omega

theorem site_radius (h : ‖Stair.point m x‖ ≤ r) : x ∈ box (radius m r) := by
  rw [Stair.norm_point,div_le_iff₀ (Nat.cast_pos.mpr (width_pos _))] at h
  have hh := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mp h
  refine (box_mem_iff _ _).mpr fun i => ?_
  have he : (x i).natAbs ≤ radius m r := Nat.le_floor (by
    simpa only [Nat.cast_natAbs,Int.cast_abs,Int.norm_eq_abs] using hh i)
  omega

theorem allowance (hr : 0 ≤ r) (ht : t < 1/2)
    (h : (width q:ℝ) / width m ≤ t-r) : radius m r + q ≤ m - border m t := by
  have ht₀ : 0 ≤ t := hr.trans (sub_nonneg.mp ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h))
  rw [exact_radius m ht₀ ht]
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hh := (div_le_iff₀ hw).mp h
  have hl : (q:ℝ) ≤ width q := Nat.cast_le.mpr (by unfold width; omega)
  have hm : (radius m r:ℝ) ≤ r*width m := Nat.floor_le (mul_nonneg hr hw.le)
  apply Nat.le_floor
  rw [Nat.cast_add]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
