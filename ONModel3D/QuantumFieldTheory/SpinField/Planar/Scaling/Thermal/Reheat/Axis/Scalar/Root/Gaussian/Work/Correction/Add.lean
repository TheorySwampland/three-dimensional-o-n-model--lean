module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Expansion.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Level

/-! The moving thermal Stokes pairing splits against every continuous spectator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity linearArray full correctionArray continuous_probe reportBox)
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law (answer root_count Spread)

variable {n : ℕ} {h C : ℝ} {B : Potential} {X Y Z : Observable}

theorem pairing_add (ν : Grid.Law) (hx : Continuous X) (hz : Continuous Z)
    (a : Site) (hy : Continuous Y) :
    pairing ν (X + Z) a Y = pairing ν X a Y + pairing ν Z a Y := by
  have hi := ((continuous_move hx a).mul hy).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hj := ((continuous_move hz a).mul hy).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  change (∫ σ, (move a X σ + move a Z σ) * Y σ ∂ν.toMeasure) =
    (∫ σ, move a X σ * Y σ ∂ν.toMeasure) + ∫ σ, move a Z σ * Y σ ∂ν.toMeasure
  simp_rw [add_mul]
  exact integral_add hi hj

theorem linear_continuous (d : Design) (s : Scale n d.A h)
    (b : Length.Band) (P : Potential) (a : Site) :
    Continuous (linearArray (XY.freeState b) d.window (Grid.heights d.k d.height)
      d.k d.A P h n a) := by
  have hh : h ≤ 1 := (le_mul_of_one_le_right s.spacing.le s.depth).trans
    (by linarith only [s.small])
  unfold linearArray Stress.Fixed.contraction
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((d.cell_local b s.positive s.spacing hh i j).continuous.const_mul
      ((n:ℝ)^3)).const_mul _

theorem full_pairing (d : Design) (s : Scale n d.A h) (b : Length.Band)
    (hv : Response.Flux.Regular (Response.Flux.field (velocity B)) C) (a : Site) (hY : Continuous Y) :
    let ν := XY.freeState b
    let H := Grid.heights d.k d.height
    pairing ν (full ν d.window H d.k n h (depth d.A h) B a) a Y -
      pairing ν (linearArray ν d.window H d.k d.A B h n a) a Y =
    pairing ν (correctionArray ν d.window H d.k d.A B Response.Flux.quadratic h n a) a Y +
      pairing ν (correctionArray ν d.window H d.k d.A B Response.Flux.remainder h n a) a Y := by
  intro ν H
  have hi := linear_continuous d s b B a
  have hj := (Taylor.quadratic s b d.window H d.hk hv a).1.scalar.continuous
  have hl := (Taylor.remainder s b d.window H d.hk hv a).scalar.continuous
  rw [Stokes.full_expansion s (Detect.Row.of_band b) d.window H d.hk hv a,
    pairing_add ν (hi.add hj) hl a hY,pairing_add ν hi hj a hY]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
