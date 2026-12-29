module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Detour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Terminal

/-! The six returns along a sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {n r d : ℕ → ℕ} {Z : ℕ → Observable}

/-- Return the negative vertical arm after the four transverse arms have
already reached their final vertical positions. -/
private theorem return_bottom (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z)
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    {B : ℕ → Arm → Block} (H : ∀ᶠ j in atTop, Layout (n j) (d j) ∅ (B j)) :
    Vanishes θ μ Z B := by
  refine step hν hm ht (by decide : bottom.1 ≠ 0) hd
    (a := bottom) (u := fun j => level (n j) (d j)) (H.mono fun _ hj => hj.bottom_split) ?_
  intro t hₜ
  refine step hν hm ht (by decide : right.1 ≠ 2) hd
    (a := bottom) (u := fun j => 4 * (n j : ℤ)) ?_ ?_
  · filter_upwards [H,hₜ] with j hj htj
    exact hj.detour_split htj
  · intro s hs
    refine terminal hν hm ht hd ?_
    filter_upwards [H,hₜ,hs] with j hj htj hsj
    exact hj.final_frame htj hsj

theorem return_layout (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z)
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    (S : Finset Arm) (hS : S ⊆ transverse)
    {B : ℕ → Arm → Block} (H : ∀ᶠ j in atTop, Layout (n j) (d j) S (B j)) :
    Vanishes θ μ Z B := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact return_bottom hν hm ht hd H
  | @insert a S hnot ih =>
    have ha := (mem_transverse a).mp (hS (Finset.mem_insert_self _ _))
    refine step hν hm ht ha hd (a := a) (u := fun j => level (n j) (d j))
      (H.mono fun _ hj => hj.split ha) ?_
    intro t hₜ
    refine ih (Finset.subset_insert _ _ |>.trans hS) ?_
    filter_upwards [H,hₜ] with j hj htj
    exact hj.advance ha hnot htj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
