module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Amplitude
import Mathlib.Tactic.Ring

/-! The delayed pair kernel is holomorphic at every positive real
part. At a real time difference it splits into two undamped phases
and a common positive heat multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory Complex QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open Turn (origin)
open Boost (Event)
open NonGaussian.Harmonic.Spectrum (Law place)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped InnerProductSpace ComplexConjugate Topology

def signal (d : ℂ) (y : Plane) (z : EnergyPoint) : ℂ :=
  exp (-(d * z.1) + I * (⟪z.2,y⟫_ℝ : ℝ))

def delay (σ : Measure EnergyPoint) (y : Plane) (d : ℂ) : ℂ :=
  ∫ z, signal d y z ∂σ

def heat (ε : ℝ) (z : EnergyPoint) := Real.exp (-(ε * z.1))

variable {P : Point 2 → ℝ} {σ : Measure EnergyPoint} (h : Law P σ) {t : ℝ} {d : ℂ}

include h in
theorem delay_real (y : Plane) (ht : 0 < t) : delay σ y t = ↑(P (place t y)) := by
  rw [delay,← h.represent t ht y]
  simp only [signal,packetEnergyFourierKernel,ofReal_neg,ofReal_mul]

include h in
theorem delay_diff (y : Plane) (hd : 0 < d.re) : DifferentiableAt ℂ (delay σ y) d := by
  have hc (w : ℂ) : Continuous (signal w y) := by unfold signal; fun_prop
  have hh (z : EnergyPoint) : Differentiable ℂ (fun w => signal w y z) := by
    unfold signal
    fun_prop
  refine (h.analytic hc hh (half_pos hd) ?_).differentiableAt
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hd))] with w hw
  intro z hz
  simp only [signal,norm_exp,add_re,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    I_re,zero_mul,add_zero]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw.le
    ((abs_nonneg (z.2 0)).trans (hz 0))))

theorem signal_realTime (ε : ℝ) (p q : Event) (z : EnergyPoint) :
    signal ((ε:ℂ) + -I * ((q.1 - p.1 : ℝ) : ℂ)) (q.2 - p.2) z =
      (heat ε z : ℂ) * (conj (Boost.wave (origin p z)) * Boost.wave (origin q z)) := by
  simp only [signal,heat,Boost.wave,origin,← exp_conj,map_mul,conj_I,conj_ofReal,ofReal_exp,
    ← exp_add,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,PiLp.sub_apply]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
end
