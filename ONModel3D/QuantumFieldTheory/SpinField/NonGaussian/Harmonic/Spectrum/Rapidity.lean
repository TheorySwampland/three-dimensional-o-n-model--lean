module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Analytic

/-! Complex rapidity interpolates the two coordinate transformations. Local exponential domination holds along the full real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}

def aCoeff (t u : ℝ) (z : ℂ) := -t * Complex.cosh z + I * u * Complex.sinh z
def bCoeff (t u : ℝ) (z : ℂ) := -t * Complex.sinh z + I * u * (Complex.cosh z - 1)

def wave (i : Fin 2) (t : ℝ) (y : Plane) (z : ℂ) (q : EnergyPoint) :=
  Complex.exp (aCoeff t (y i) z * q.1 + bCoeff t (y i) z * q.2 i + I * (inner ℝ q.2 y : ℝ))

theorem wave_real (i : Fin 2) (t : ℝ) (y : Plane) (r : ℝ) (q : EnergyPoint) :
    wave i t y r q = packetEnergyFourierKernel t y (boost i r q) := by
  simp only [wave,aCoeff,bCoeff,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
    packetEnergyFourierKernel,boost,inner_add_left,real_inner_smul_left,basis_left]
  congr 1
  push_cast
  ring

theorem wave_imag (i : Fin 2) (t : ℝ) (y : Plane) (r : ℝ) (q : EnergyPoint) :
    wave i t y (r*I) q = packetEnergyFourierKernel (turnTime i r t y) (turn i r t y) q := by
  simp only [wave,aCoeff,bCoeff,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,packetEnergyFourierKernel,turnTime,turn,
    inner_add_right,real_inner_smul_right,basis_right]
  congr 1
  push_cast
  linear_combination (y i:ℂ) * q.1 * Complex.sin r * Complex.I_sq

theorem wave_bound (z : ℂ) (he : (aCoeff t (y i) z).re + |(bCoeff t (y i) z).re| ≤ -d)
    {q : EnergyPoint} (hq : q ∈ coordinateSpectralCone) :
    ‖wave i t y z q‖ ≤ Real.exp (-(d*q.1)) := by
  rw [wave,Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
  have hp := mul_le_mul_of_nonneg_left (hq i) (abs_nonneg (bCoeff t (y i) z).re)
  rw [← abs_mul] at hp
  linarith [mul_le_mul_of_nonneg_right he ((abs_nonneg _).trans (hq i)),
    (le_abs_self _).trans hp]

theorem Law.rapidity (h : Law G σ) (ht : 0 < t) (i : Fin 2) (y : Plane) :
    AnalyticOnNhd ℂ (fun z => ∫ q, wave i t y z q ∂σ) (range Complex.ofReal) := by
  rintro _ ⟨r,rfl⟩
  have hs : (aCoeff t (y i) r).re + |(bCoeff t (y i) r).re| < 0 := by
    simp [aCoeff,bCoeff,← Complex.ofReal_cosh,← Complex.ofReal_sinh,abs_mul,abs_of_pos ht]
    linarith [mul_pos ht (cosh_gap r)]
  obtain ⟨c,hc,hc'⟩ := exists_between hs
  apply h.analytic (F := wave i t y) _ _ (neg_pos.mpr hc')
  · have hu : Continuous (fun z => (aCoeff t (y i) z).re + |(bCoeff t (y i) z).re|) := by
      unfold aCoeff bCoeff
      fun_prop
    filter_upwards [(hu.tendsto r).eventually (ge_mem_nhds hc)] with z hz
    exact fun q hq => wave_bound z (by rwa [neg_neg]) hq
  · intro z
    unfold wave
    fun_prop
  · intro q
    unfold wave aCoeff bCoeff
    fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
