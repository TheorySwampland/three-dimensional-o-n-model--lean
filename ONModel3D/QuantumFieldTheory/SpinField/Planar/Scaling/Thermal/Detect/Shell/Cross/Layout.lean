module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Cost

/-! The square bound for the six arms at fixed width, at every coupling
below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

variable {n p : ℕ} {A : ℝ}

def branchCut (hc : Costs β n p A) (hu : u + 8 * w ≤ n) (hw : p + 2 ≤ w) (i : Arm) :
    Joint.Branch β A (branch u w i) (output u w i) (input u w i) where
  piece := piece u w i
  seam := seam u w i
  layout := branch_family (by omega) u i
  price := hc.positive
  pay b := by
    unfold output input seam
    cases b <;> exact hc.section (by omega) (by omega) _ _

def layout (hc : Costs β n p A) (hu : u + 8 * w ≤ n) (hw : p + 2 ≤ w)
    (hs : 0 < s) (hps : p ≤ s) (hsu : 4 * s ≤ u) :
    Joint.Layout β A (volume u w) (box (4 * s)) (box s) (cubeWall (4 * s))
      (branch u w) (output u w) (input u w) where
  seam := root u w
  family := marked_family (by omega) hs hsu
  branch := branchCut hc hu hw
  price := hc.positive
  source := hc.central hs (by omega) hps
  input i := by
    unfold input root
    exact hc.section (by omega) (by omega) _ _

theorem square [Coupling β] (hc : Costs β n p A) (hu : u + 8 * w ≤ n) (hw : p + 2 ≤ w)
    (hs : 0 < s) (hps : p ≤ s) (hsu : 4 * s ≤ u)
    {d : ℝ} (hd : 0 ≤ d) {X Y : Observable} (hf : Continuous X)
    (hX : DependsOn X (box (s - 1) : Set Site)) (hh : Continuous Y)
    (hy : DependsOn Y (unionOf (output u w) : Set Site)) (hb : ∀ σ, |Y σ| ≤ 1)
    (ht : Joint.Products β (volume u w) (output u w) X d) :
    (∫ σ, X σ * Y σ ∂(volumeLaw β (volume u w) 0 (exterior 0)).toMeasure)^2 ≤
      d * A ^ 19 * prediction β X s := by
  have hl := layout hc hu hw hs hps hsu
  refine (Joint.Layout.wall hl (open_passage (by omega) u) hs hd hf hX hh hy hb ht).trans_eq ?_
  rw [show Fintype.card Arm = 6 by decide, Fintype.card_option,
    show Fintype.card Arm = 6 by decide]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
