module

public import UniqueCFT.Geometry.Pulse.SliceCone
public import UniqueCFT.Geometry.Wedge.Plane
import Mathlib.Tactic.Ring

/-! Time sections of open spacetime regions and their behavior under translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane plane_eq time position atTime timeVector continuous_atTime_left
  time_atTime position_atTime atTime_position spacelike_dist)

def slice (s : ℝ) (z : ℂ) : Point := ofSpaceTime s z.im z.re

def sectionAt (s : ℝ) (U : Set Point) : Set ℂ := slice s ⁻¹' U

private theorem slice_atTime (s : ℝ) (z : ℂ) : slice s z = atTime s z := by
  simp [slice,atTime,plane,timeVector,ofSpaceTime,sub_eq_add_neg]

theorem slice_zero (z : ℂ) : slice 0 z = plane z := (plane_eq z).symm

theorem section_zero (U : Set Point) : sectionAt 0 U = plane ⁻¹' U := by
  ext z
  simp only [sectionAt,mem_preimage,slice_zero]

theorem section_open (s : ℝ) {U : Set Point} (hU : IsOpen U) : IsOpen (sectionAt s U) := by
  rw [sectionAt,show slice s = atTime s from funext (slice_atTime s)]
  exact hU.preimage (continuous_atTime_left s)

theorem slice_eq (p : Point) : slice (time p) (position p) = p := by
  rw [slice_atTime,atTime_position]

theorem slice_add (s r : ℝ) (z y : ℂ) : slice s z + slice r y = slice (s+r) (z+y) := by
  ext <;> simp [slice,ofSpaceTime,Complex.add_re,Complex.add_im] <;> ring

theorem section_shift (s r : ℝ) (y : ℂ) (U : Set Point) :
    sectionAt s (shifted (slice r y) U) = (· + y) ⁻¹' sectionAt (s+r) U := by
  ext z
  change slice s z + slice r y ∈ U ↔ slice (s+r) (z+y) ∈ U
  rw [slice_add]

theorem slice_space (s r : ℝ) (z y : ℂ) :
    spacelike (slice s z) (slice r y) ↔ |s-r| < dist z y := by
  simp only [slice_atTime,spacelike_dist,time_atTime,position_atTime]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
