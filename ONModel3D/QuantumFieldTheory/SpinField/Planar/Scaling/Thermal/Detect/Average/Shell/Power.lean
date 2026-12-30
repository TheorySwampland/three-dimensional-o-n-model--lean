module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Abel

/-! Uniform powers for the two lattice radius units, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Filter
open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {d : Rate} {l n B p : ℕ} {M δ m C N : ℝ}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable (g : Problem n M δ m B)

theorem scale (hν : Row β ν) (hb : 0 < B) :
    boxSum ν g.R ≤ 4 * slidingConstant * boxSum ν B := by
  have hr := hb.trans_le g.unit_le
  have ha := hν.boxSum_scale hb g.unit_le
  have he := (div_le_iff₀ (by positivity : 0 < (g.R:ℝ) ^ 2)).mp ha
  have hu : (g.R : ℝ) ≤ 2 * B := by exact_mod_cast g.unit_ge
  have hc := slidingConstant_pos
  have hx := hν.boxSum_pos B
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (by positivity : 0 ≤ slidingConstant * (boxSum ν B / (B:ℝ)^2))).trans
  rw [mul_pow, ← mul_assoc, mul_right_comm _ ((2 : ℝ) ^ 2),
    mul_assoc slidingConstant _ ((B : ℝ) ^ 2), div_mul_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

theorem normalize (hν : Row β ν) (hb : 0 < B)
    {T : ℝ} (hT : T ≤ N ^ (96*p)) (hp : 1 ≤ N) (hc : 4 * slidingConstant ≤ N) :
    T / boxSum ν B ≤ N ^ (96*(p+1)) / boxSum ν g.R := by
  have hx := hν.boxSum_pos B
  have hy := hν.boxSum_pos g.R
  have hu := ((Problem.scale g) hν hb).trans (mul_le_mul_of_nonneg_right hc hx.le)
  apply (div_le_div_iff₀ hx hy).mpr
  calc
    _ ≤ N ^ (96*p) * (N * boxSum ν B) :=
      mul_le_mul hT hu hy.le (pow_nonneg (zero_le_one.trans hp) _)
    _ = N ^ (96*p+1) * boxSum ν B := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) hx.le

end Problem

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Stress.Fixed.Construction.Mesh.Height.Minimum (mem_cube)
open scoped Classical

variable {n B : ℕ} {M δ m : ℝ}

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable (g : Problem n M δ m B)

variable (β) in
def μ : Channel.State := volumeLaw β (move g.y (box (20 * B))) 0 g.σ

theorem resamples (hB : 0 < B) : ResamplesWindow β g.W (Problem.μ β g) := by
  have he : neighborhood g.W ⊆ move g.y (box (20 * B)) :=
    (neighbor_ball g.y (7 * B)).trans
      (map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega)))
  intro F
  exact integral_resample_of_interior β he 0 g.σ (observe F)

end Problem

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
