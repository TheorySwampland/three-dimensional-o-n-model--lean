module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Estimate

/-! The free-volume record estimate for any separated pair of cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
open Plan.Scale (State)

variable {x : Site} {r R : ℕ}

def cube (x : Site) (r R : ℕ) : Side :=
  ⟨move x (box R), move x (box r), move x (cubeWall R)⟩

private theorem center (x : Site) (R : ℕ) : x ∈ move x (box R) := by
  rw [Tail.moved, sub_self, Pressure.box_mem_iff]
  intro i
  simp

theorem ready (o : ↥Ω) (hr : r < R) (ha : move x (box R) ⊆ Ω) :
    Ready o (cube x r R) where
  inside := ha
  window := Tail.inside hr.le
  wall a h := (Tail.moved a x).mpr (Finset.mem_sdiff.mp ((Tail.moved a x).mp h)).1
  nonempty := ⟨⟨x,ha (center x R)⟩, mem_region.mpr (center x R)⟩
  boundary := Cube.boundary o (by omega) ha

/-- The two sign systems cost four per active cluster. The family bound
is paid once on each side, uniformly in the number of test functions. -/
theorem records (ν : State) :
    ∃ M A : ℝ, 1 ≤ M ∧ 1 ≤ A ∧ Scale.Records ν M A := by
  refine ⟨4, max 1 (16 * Real.sqrt (11 * Real.exp 11)), by norm_num, le_max_left .., ?_⟩
  intro r R x Λ _ hr S T hS hT hd hd' hm hn L hl hl' hrot _ ι _ X Y hX hY hy he hb
  let o : ↥Λ := ⟨0,hS (center 0 R)⟩
  have hs := ready o hr hS
  have ht := ready o hr hT
  have hst : Remote o (cube 0 r R) (cube x r R) :=
    ⟨region_disjoint (hd.mono (subset_neighborhood S) (Finset.Subset.refl T)),
      Cube.separate o hS hT hd hd'⟩
  have h₁ : Admissible (cube 0 r R) X := by
    refine ⟨hX.continuous, ?_, hX.even, hX.bound⟩
    intro i σ τ h
    refine hX.localize i (fun a ha => h a ?_)
    exact (Tail.moved a 0).mpr (by rw [sub_zero]; exact ha)
  have h₂ : Admissible (cube x r R) Y := ⟨hY, hy, he, hb⟩
  exact (estimate hs ht hst hm hn h₁ h₂ hl hl' hrot).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
