module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

/-! Comparing arbitrary transverse translates requires an upper bound
for the joint star integral only on the axial pair of boxes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open StatisticalMechanics.PhaseDiagram NonGaussian
open Ring.Lattice.Certificate (joint mean)
open Stress.Fixed.Construction.WallGate (ExteriorPin)

def Normalized (β : ℝ) (s : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    joint (XY.freeState β) (cube s 0) (cube s (center s)) 0 (center s) t ≤
      C * (mean (XY.freeState β) (cube s 0) 0 t *
        mean (XY.freeState β) (cube s (center s)) (center s) t)

private theorem axial_far (s : ℕ) (x : Site) (hx : x ∈ cube s (center s)) :
    10 * (s:ℝ) ≤ ‖x-0‖ := by
  have hc : ‖center s‖ = 40 * (s:ℝ) := by
    rw [center, Pi.norm_single, Int.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have h := norm_sub_norm_le (center s) x
  rw [hc, norm_sub_rev] at h
  rw [sub_zero]
  linarith only [h, mem_cube.mp hx, Nat.cast_nonneg (α := ℝ) s]

theorem normalized_of_pin {C β : ℝ} {s : ℕ} (hpin : ExteriorPin C)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) : Normalized β s C :=
  fun _ ht => Ring.Star.joint_le hpin hβ.1.le hβ.2 ht hs 0
    (cube s 0) (cube s (center s)) (centre_mem _ _) (centre_mem _ _)
    (fun _ hx => (mem_cube.mp hx).trans (le_mul_of_one_le_left (by positivity) one_le_two))
    (axial_far s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
