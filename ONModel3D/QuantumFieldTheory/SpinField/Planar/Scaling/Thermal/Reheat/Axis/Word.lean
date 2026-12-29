module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic

/-! Ordered real-time identities give a scale-fixed heated law and a
conformal kernel in the component normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Collision (powerKernel)
open Equator.Rigid (Calibrated line)
open ConformalFieldTheory.Ward (RealTime)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)

variable {S : LatticeFamily} {Q : FieldLaw 2} {B : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {η c C Δ : ℝ}

private theorem component_conformal_of_realTime (hm : Reconstructs Q B W)
    (hs : ∀ n l, RealTime Δ (W n l)) : Conformal (componentKernel Q) Δ := by
  let s : Spacing := ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  have hr := reconstructs_smul hm s
  have ht (n : ℕ) (l : Fin n → Fin 2) : RealTime Δ ((s.val : ℂ)^n • W n l) := by
    intro f hf g hg
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hs n l f hf g hg, mul_zero]
  obtain ⟨K, hk, ha⟩ := FirstZero.Ball.exists_analytic hr
  exact Equator.Projection.conformal_of_realTime hr
    (Equator.Magnetic.represents hr.1 hk) (Equator.Magnetic.analytic hr.1 hk ha) ht

theorem word_of_realTime (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (hm : Reconstructs Q B W)
    (hu : Calibrated Q Δ) (ha : 0 < line Q 1) (hs : ∀ n l, RealTime Δ (W n l)) :
    Scales Q Δ ∧ Conformal (componentKernel Q) Δ := by
  have hunit : profile Q 1 = 1 := by
    obtain ⟨b, a, z, hr⟩ := hQ
    exact hr.profile_one hS hg hη hc
  have hline : 2 * line Q 1 = 1 := (component Q one_pos).symm.trans hunit
  have hK := (Equator.Projection.intrinsic hm).1
  have hp (r : ℝ) (hr : 0 < r) : profile Q r = r ^ (-2*Δ) := by
    have he : line Q r = line Q 1 * powerKernel Δ (axisPoint r) 0 :=
      hu.pair ha hm.1 hK _ _ (axis_ne hr)
    have hrad : Interaction.radius (axisPoint r - 0) = r := by
      simp [Interaction.radius, axisPoint, Pi.single_apply, Real.sqrt_sq hr.le]
    rw [component Q hr, he, ← mul_assoc, hline, one_mul, powerKernel, hrad]
  have hh : Higher Q Δ :=
    Higher.of_all (Equator.Projection.higher hm (fun n _ _ l => hs n l))
  exact ⟨hh.scales hS hg hη hc hC hQ hp, component_conformal_of_realTime hm hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
