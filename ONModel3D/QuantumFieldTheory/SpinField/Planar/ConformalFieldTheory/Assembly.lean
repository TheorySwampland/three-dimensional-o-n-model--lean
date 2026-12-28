module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Representation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Classify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Unit

/-! A single locally inverting competing law suffices once the
magnetic limit has been selected. Classification, dilation and the
strict endpoint use the original free state throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision
open Scaling.FirstZero Scaling.FirstZero.Ball MeasureTheory Filter
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : State} {S : LatticeFamily}

/-- The unit change applies simultaneously to all orders and both real components. -/
theorem of_full_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) (hpatch : HasPatch ν S) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ := by
  obtain ⟨z, μ, Δ, hw, hg, hcov⟩ := Collision.exists_unit hν hS hf
  have hs := (hw.consequences hg (hw.double hg hcov)).1
  let c : Spacing := ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  have hc : c.val ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hm : Input ν S (Collision.adjust c z) (Orbit.change c μ) Δ := hw.adjust c
  obtain ⟨M, W, hr⟩ := hm.reconstructs
  obtain ⟨K, hk, hk'⟩ := exists_analytic hr
  have hU := unit hw hcov hc hr hk
  have hN := real_covariance hw hcov hc
  have hcon := (hpatch.transfer hm).conformal hr hk hk' hm.scales
  have hrep := Compact.represents hm hr.1 hk hN
  have hlaw : Stress.ConformalLaw (Orbit.change c μ) Δ :=
    Transformation.Vector.conformal_law hm hcon (fun k l u hu => (hrep k l u hu).2)
  obtain ⟨h₂, h₄⟩ := nonzero hm hr
  exact ⟨_, _, M, W, K, Δ, ⟨hm.limit, hm.nondegenerate, hm.marginal, hr, h₂, h₄, hm.strict, hm.lower,
      hs, hm.scales, orthogonal_limit hm.free hm.raw hm.limit.1, hlaw, hN, hk, hk', hcon, hU, hrep⟩,
    ⟨FirstZero.Ball.classify hm hr, competitor_all_moments hν hS hf, unique_exponent hm⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
