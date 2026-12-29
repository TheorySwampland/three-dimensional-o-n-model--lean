module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Pair
import Mathlib.MeasureTheory.Integral.Prod

/-! The mixed pairing of a damped point packet with a real-time
window is the integral of the delayed two-point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law kernel_norm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open Equator.Rigid.Special.Axis
open scoped ComplexConjugate InnerProductSpace

private theorem packet_phase (t : ℝ) (x : Plane) (q : EnergyPoint) :
    packetEnergyFourierKernel t x q = (Reading.heat t q : ℂ) * Boost.wave (Turn.origin (0,x) q) := by
  have hz : Boost.wave (Turn.origin (0,0) q) = 1 := by simp [Turn.origin, Boost.wave]
  simpa [Reading.signal, packetEnergyFourierKernel, hz, Complex.ofReal_neg, Complex.ofReal_mul]
    using Reading.signal_realTime t (0,0) (0,x) q

theorem packet_read {P : Point 2 → ℝ} {σ : Measure EnergyPoint}
    (h : Law P σ) (z : Embedding.Site) {f : Boost.Event → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) {v : Lp ℂ 2 σ}
    (hv : ⇑v =ᵐ[σ] Reading.read f) :
    ⟪Embedding.packet h z, v⟫_ℂ =
      ∫ p : Boost.Event, (f p : ℂ) *
        Reading.delay σ (p.2-z.2) ((z.1.val:ℂ) + -Complex.I * (p.1:ℂ)) := by
  have := h.locallyFinite
  let F (p : Boost.Event) (q : EnergyPoint) :=
    Reading.source f q p * conj (packetEnergyFourierKernel z.1.val z.2 q)
  have hi : Integrable (Function.uncurry F) (volume.prod σ) := by
    refine ((hf.integrable_of_hasCompactSupport hc).norm.mul_prod (h.integrable z.1.property)).mono'
      ?_ (.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F Reading.source Boost.wave Turn.origin packetEnergyFourierKernel
      fun_prop
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_conj, Reading.norm_source, kernel_norm]
      exact le_rfl
  calc
    _ = ∫ q, Reading.read f q * conj (packetEnergyFourierKernel z.1.val z.2 q) ∂σ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Embedding.packet_apply h z, hv] with q hz hq
      rw [RCLike.inner_apply, hz, hq]
    _ = ∫ q, (∫ p : Boost.Event, F p q) ∂σ := by
      simp only [Reading.read, F, integral_mul_const]
    _ = ∫ p : Boost.Event, ∫ q, F p q ∂σ := (integral_integral_swap hi).symm
    _ = _ := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      change (∫ q, F p q ∂σ) = (f p : ℂ) *
        ∫ q, Reading.signal ((z.1.val:ℂ) + -Complex.I * (p.1:ℂ)) (p.2-z.2) q ∂σ
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun q => ?_)
      have hs := Reading.signal_realTime z.1.val (0,z.2) p q
      simp only [sub_zero] at hs
      dsimp only [F]
      rw [Reading.source, packet_phase, map_mul, Complex.conj_ofReal, hs]
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
