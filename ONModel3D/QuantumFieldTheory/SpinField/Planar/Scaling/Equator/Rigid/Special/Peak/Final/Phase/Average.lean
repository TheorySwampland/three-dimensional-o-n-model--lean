module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Cell
import Mathlib.Tactic.Positivity

/-! Average over the physical cell by scaling the unit
cube and translating by the actual lattice position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

theorem average (F : Frame) (z : Site) (f : Point 2 → ℝ) :
    ((exp F.t)^3)⁻¹ * (∫ x in cube, f (offset F x + F.position z)) =
      ∫ y in square F z, f y := by
  let g := (square F z).indicator f
  have he : (fun x => g (offset F x+F.position z)) =
      Root.cell.indicator (fun x => f (offset F x+F.position z)) := by
    funext x
    by_cases hx : x ∈ Root.cell
    · exact (indicator_of_mem ((in_square F z x).mpr hx) f).trans
        (indicator_of_mem hx (fun x => f (offset F x+F.position z))).symm
    exact (indicator_of_notMem (mt (in_square F z x).mp hx) f).trans
      (indicator_of_notMem hx _).symm
  rw [← setIntegral_congr_set cube_eq,← integral_indicator Root.measurableSet_cell,← he]
  change ((exp F.t)^3)⁻¹ * (∫ x, (fun y => g (y+F.position z)) (exp (-F.t) • x)) = _
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2)) (fun y => g (y+F.position z)) (exp (-F.t)) (hR := (exp_pos _).le),
    integral_add_right_eq_self,show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    smul_eq_mul,exp_neg,inv_pow,inv_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact integral_indicator (square_measurable F z)

theorem offset_le (F : Frame) (hx : x ∈ cube) : ‖offset F x‖ ≤ exp (-F.t) :=
  (Construction.Response.Cell.displacement hx _).trans_eq (abs_of_pos (exp_pos _))

theorem index_near (F : Frame) (x : Point 2) :
    ‖x - F.position (index F x)‖ ≤ exp (-F.t) := by
  let z := index F x
  let y := exp F.t • (x - F.position z)
  have he : offset F y = x - F.position z := by
    unfold offset y
    rw [smul_smul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',one_smul]
  have hy : y ∈ Root.cell := (in_square F z y).mp (by rw [he,sub_add_cancel]; exact rfl)
  have hh : y ∈ cube := by
    rw [cube,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2)]
    intro i
    obtain ⟨hl,hu⟩ := Root.mem_cell.mp hy i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by simpa only [neg_div] using hl,hu.le⟩
  rw [show index F x = z from rfl,← he]
  exact offset_le F hh

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
