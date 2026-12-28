module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-!
# Aligning the two-point and component units

The shell projection uses unit amplitude for the dot-product kernel.
A single positive conversion factor per leg keeps the prescribed real
kernel throughout the argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling
open scoped Topology ComplexConjugate
open Fixed.Construction QFTInfra.Field.CorrelationFunction


/-- A common regular lattice unit for the shell comparison and every
finite Cartesian moment. -/
structure Channel (ν : State) (z : UnitFn) (K : Kernel 2) (Δ c : ℝ) : Prop where
  regular : Regular ν z Δ
  grid : GridLimit ν z (powerKernel Δ)
  pos : 0 < c
  spin : ∀ n, HasSpinKernelLimit ν z (fun m l x => c ^ m * K m l x) n

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

theorem exists_channel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (w : UnitFn) (c : ℝ), Channel ν w K Δ c := by
  obtain ⟨w, hw, _⟩ := exists_regular_proxy hν hS h
  obtain ⟨C, hC, hg⟩ := hw.power
  let c : Spacing := ⟨(Real.sqrt C)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC)⟩
  refine ⟨adjust c w, c.val, hw.toRegular.adjust c, ?_, c.property, ?_⟩
  · intro x y hxy a ha u v hu hv
    have ht := (hg x y hxy a ha u v hu hv).const_mul (c.val ^ 2)
    have hc : c.val ^ 2 * C = 1 := by
      change (Real.sqrt C)⁻¹ ^ 2 * C = 1
      rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
    rw [← mul_assoc, hc, one_mul] at ht
    simpa only [adjust, mul_pow, mul_assoc] using ht
  intro n l y hy a ha x hx
  have hf := h.has_full_limit plateau plateau_ne_zero
  have ht := spinKernelLimit_of_fieldLimit hν hS hf hw.limit h.reconstruction.1 h.separated
    n l y hy a ha x hx
  simpa only [adjust, mul_pow, mul_assoc] using ht.const_mul (c.val ^ n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge
end
