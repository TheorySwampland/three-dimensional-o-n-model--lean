module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time.Slope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level

/-! Evaluate the energy-square Laplace integral by a time derivative of the primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time

open MeasureTheory Set Filter
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence.Radial (Form Shifts Plane primitive)
open Equator.Rigid.Special.Axis.Probe (Clock)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology InnerProductSpace

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}

private theorem kernel_axis (s : ℝ) (z : EnergyPoint) :
    packetEnergyFourierKernel s 0 z = (Real.exp (-(s*z.1)) : ℂ) := by
  simp [packetEnergyFourierKernel]

omit [CompleteSpace E] in
theorem packet_quotient (hσ : Law P σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖t⁻¹ • (primitive w (s+t,0) - primitive w (s,0))‖^2 = ∫ z, quotient s t z ∂σ := by
  let p : Embedding.Site := (⟨s+t,add_pos hs ht⟩,0)
  let q : Embedding.Site := (⟨s,hs⟩,0)
  have he : primitive w (s+t,0) - primitive w (s,0) =
      J (Embedding.packet hσ p - Embedding.packet hσ q) := by
    rw [map_sub,hJ p,hJ q]
  rw [he,norm_smul,J.norm_map,mul_pow,Real.norm_eq_abs,sq_abs,Divergence.Radial.lp_sq,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Embedding.packet hσ p) (Embedding.packet hσ q),
    Embedding.packet_apply hσ p,Embedding.packet_apply hσ q] with z hz hp hq
  rw [hz,Pi.sub_apply,hp,hq]
  change _ * ‖packetEnergyFourierKernel (s+t) 0 z - packetEnergyFourierKernel s 0 z‖^2 = _
  rw [kernel_axis,kernel_axis,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    add_mul,neg_add,Real.exp_add,← mul_sub_one,quotient,mul_pow,mul_pow,
    ← Real.exp_natCast_mul]
  push_cast
  rw [show 2 * -(s * z.1) = -(2*s*z.1) by ring]
  ring

theorem time_laplace (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hσ : Law P σ)
    (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    {s : ℝ} (hs : 0 < s) :
    (∫ z, z.1^2 * Real.exp (-(2*s*z.1)) ∂σ) = ‖w 0 (s,0)‖^2 := by
  have ht := (hw.primitive_time h hV (q := (s,0)) hs).tendsto_slope_zero_right.norm.pow 2
  refine tendsto_nhds_unique_of_eventuallyEq (laplace_limit hσ hs) ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add,add_zero]
  exact (packet_quotient hσ J hJ hs ht).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time
end
