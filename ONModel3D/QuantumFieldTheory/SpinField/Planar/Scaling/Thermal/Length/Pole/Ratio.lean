module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

/-! Project two translated boxes onto the coordinate axis while
preserving the finite-strength normalization. One upper pin estimate
at the axial pair suffices for all transverse displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open Ring.Lattice.Certificate
open Stress.Fixed.Construction.WallGate (ExteriorPin)

variable {s N : ℕ} {c d : Site} {i : Fin 3} {β t z C : ℝ}

theorem cubes_disjoint (hs : 1 ≤ s) (hd : (d i - c i).natAbs = 40*s) :
    Disjoint (cube s c) (cube s d) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := abs_le.mp (coord_cube hx i)
  have h₂ := abs_le.mp (coord_cube hy i)
  omega

private theorem axial_far (s : ℕ) (x : Site) (hx : x ∈ cube s (center s)) :
    10 * (s:ℝ) ≤ ‖x-0‖ := by
  have hc : ‖center s‖ = 40 * (s:ℝ) := by
    rw [center, Pi.norm_single, Int.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have h := norm_sub_norm_le (center s) x
  rw [hc, norm_sub_rev] at h
  rw [sub_zero]
  linarith only [h, mem_cube.mp hx, Nat.cast_nonneg (α := ℝ) s]

theorem projected_ratio (hs : 1 ≤ s) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hd : (d i - c i).natAbs = 40*s) (hpin : ExteriorPin C) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hu : ratio (XY.freeState β) (cube s 0) (cube s (center s)) 0 (center s) t ≤ z) :
    ratio (XY.freeState β) (cube s c) (cube s d) c d t ≤ C * z := by
  have hr := (free_regular hβ).reflection
  have hhi := Ring.Star.joint_le hpin hβ.1.le hβ.2 ht hs 0
    (cube s 0) (cube s (center s)) (centre_mem _ _) (centre_mem _ _)
    (fun _ hx => (mem_cube.mp hx).trans (le_mul_of_one_le_left (by positivity) one_le_two))
    (axial_far s)
  have hlo := Ring.Star.product_le hβ.1.le (cube s c) (cube s d)
    (centre_mem _ _) (centre_mem _ _) (cubes_disjoint hs hd) ht
  rw [mean_shift hr s t (center s)] at hhi
  rw [mean_shift hr s t c, mean_shift hr s t d] at hlo
  rw [ratio, div_le_iff₀ (joint_pos ..)] at hu ⊢
  refine (project hr t hd).trans <| hu.trans <|
    (mul_le_mul_of_nonneg_left hhi hz).trans ?_
  rw [← mul_assoc, mul_comm z]
  exact mul_le_mul_of_nonneg_left hlo (mul_nonneg hC hz)

/-- The comparison is uniform in every finite ambient volume containing
the two complete boxes, including boxes touching its boundary. -/
theorem block_upper (hs : 1 ≤ s) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hd : (d i - c i).natAbs = 40*s) (hpin : ExteriorPin C) (hC : 0 ≤ C)
    (hc : cube s c ⊆ box N) (hk : cube s d ⊆ box N) (hz : 0 ≤ z)
    (hu : ∃ᶠ r in atTop, twoEnds hβ.1.le s r ≤ z) :
    Ring.Patch.τ (Bridge.freeGraph hβ.1.le (box N)) (block s N c) (block s N d) ≤ C*z := by
  let a : ↥(box N) := ⟨c,hc (centre_mem s c)⟩
  let b : ↥(box N) := ⟨d,hk (centre_mem s d)⟩
  have hdis : Disjoint (block s N c) (block s N d) :=
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp (cubes_disjoint hs hd)
      (mem_block.mp hx) (mem_block.mp hy)
  refine patch_le hβ.1.le (a := a) (b := b) (mem_block.mpr (centre_mem _ _))
    (mem_block.mpr (centre_mem _ _)) hdis fun t ht => ?_
  rw [block_image hc, block_image hk]
  exact projected_ratio hs hβ hd hpin hC ht hz (axial_le hβ.1.le hs ht hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
