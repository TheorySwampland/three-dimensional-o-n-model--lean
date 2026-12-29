module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! An integrable complex density on the joint spectrum is determined
by the delayed transverse packets. Only positive finite measures enter
the uniqueness theorem for the packet transform. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding

open MeasureTheory Filter
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (kernel_norm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (packetEnergyFourierKernel packetEnergyFourier packetEnergyFourier_injective)
open scoped ComplexConjugate InnerProductSpace

variable {σ : Measure EnergyPoint} {t : ℝ}

theorem packet_conj (t : ℝ) (y : Plane) (q : EnergyPoint) :
    conj (packetEnergyFourierKernel t y q) = packetEnergyFourierKernel t (-y) q := by
  simp only [packetEnergyFourierKernel, ← Complex.exp_conj, map_add, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem integrable_mul {f : EnergyPoint → ℂ}
    (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1) (hf : Integrable f σ) (ht : 0 ≤ t) (y : Plane) :
    Integrable (fun q => packetEnergyFourierKernel t y q * f q) σ := by
  refine hf.bdd_mul (c := 1) (by unfold packetEnergyFourierKernel; fun_prop) ?_
  filter_upwards [hσ] with q hq
  rw [kernel_norm]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq))

private theorem read {f : EnergyPoint → ℝ} (hf : Integrable f σ) (hn : ∀ q, 0 ≤ f q)
    (t : ℝ) (y : Plane) :
    (∫ q, packetEnergyFourierKernel t y q ∂σ.withDensity (fun q => ENNReal.ofReal (f q))) =
      ∫ q, packetEnergyFourierKernel t y q * f q ∂σ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun q => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hn q), Complex.real_smul, mul_comm])

variable [SigmaFinite σ]

private theorem real_zero {f : EnergyPoint → ℝ} (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1)
    (hf : Integrable f σ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, (∫ q, packetEnergyFourierKernel t y q * f q ∂σ) = 0) :
    f =ᵐ[σ] 0 := by
  let g := fun q => |f q| + f q
  have hg : Integrable g σ := hf.abs.add hf
  have hn : ∀ q, 0 ≤ g q := fun q => by
    simpa only [g, neg_add_cancel] using add_le_add_left (neg_le_abs (f q)) (f q)
  let μ : FiniteMeasure EnergyPoint :=
    ⟨σ.withDensity (fun q => ENNReal.ofReal (g q)), isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral⟩
  let ν : FiniteMeasure EnergyPoint :=
    ⟨σ.withDensity (fun q => ENNReal.ofReal |f q|), isFiniteMeasure_withDensity_ofReal hf.abs.hasFiniteIntegral⟩
  have he : μ = ν := by
    apply packetEnergyFourier_injective μ ν
      ((withDensity_absolutelyContinuous _ _).ae_le hσ)
      ((withDensity_absolutelyContinuous _ _).ae_le hσ)
    intro t ht y
    rw [packetEnergyFourier, packetEnergyFourier]
    refine (read hg hn t y).trans (Eq.trans ?_ (read hf.abs (fun q => abs_nonneg (f q)) t y).symm)
    simp only [g, Complex.ofReal_add, mul_add]
    erw [integral_add (integrable_mul hσ hf.abs.ofReal ht y) (integrable_mul hσ hf.ofReal ht y),
      h t ht y, add_zero]
    rfl
  have ha := (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable.ennreal_ofReal
    hf.abs.aemeasurable.ennreal_ofReal).mp (congrArg FiniteMeasure.toMeasure he)
  filter_upwards [ha] with q hq
  exact add_eq_left.mp ((ENNReal.ofReal_eq_ofReal_iff (hn q) (abs_nonneg (f q))).mp hq)

private theorem real_part {f : EnergyPoint → ℂ} (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1)
    (hf : Integrable f σ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, (∫ q, packetEnergyFourierKernel t y q * f q ∂σ) = 0) :
    (fun q => (f q).re) =ᵐ[σ] 0 := by
  apply real_zero hσ hf.re
  intro t ht y
  have he (q : EnergyPoint) :
      packetEnergyFourierKernel t y q * (f q).re =
        (packetEnergyFourierKernel t y q * f q +
          conj (packetEnergyFourierKernel t (-y) q * f q)) / 2 := by
    rw [map_mul, packet_conj, neg_neg, ← mul_add, Complex.add_conj]
    push_cast
    ring
  change (∫ q, packetEnergyFourierKernel t y q * (f q).re ∂σ) = 0
  simp_rw [he]
  have hi : Integrable (fun q => conj (packetEnergyFourierKernel t (-y) q * f q)) σ :=
    by
      have hj := integrable_mul hσ hf ht (-y)
      exact hj.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hj.1)
        (.of_forall fun q => (Complex.norm_conj _).le)
  rw [integral_div, integral_add (integrable_mul hσ hf ht y) hi,
    integral_conj, h t ht y, h t ht (-y), map_zero, add_zero, zero_div]

theorem packet_unique {f : EnergyPoint → ℂ} (hσ : ∀ᵐ q ∂σ, 0 ≤ q.1)
    (hf : Integrable f σ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, (∫ q, packetEnergyFourierKernel t y q * f q ∂σ) = 0) :
    f =ᵐ[σ] 0 := by
  have hi := real_part hσ (hf.mul_const Complex.I) (by
    intro t ht y
    simp_rw [← mul_assoc]
    rw [integral_mul_const, h t ht y, zero_mul])
  filter_upwards [real_part hσ hf h, hi] with q hr hi
  apply Complex.ext hr
  simpa only [Complex.mul_I_re, Pi.zero_apply, neg_eq_zero, Complex.zero_im] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding
