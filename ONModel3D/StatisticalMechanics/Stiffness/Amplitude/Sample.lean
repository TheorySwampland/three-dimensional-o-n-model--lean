module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Series
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction

/-! Sampling the Fourier transform of a compactly supported profile on a fine
lattice returns the rescaled profile exactly. No other period of the reciprocal
lattice contributes once the support fits into the unit cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory FourierTransform SchwartzMap QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open Critical (RealTest)
open scoped InnerProductSpace

/-- The profile at the momentum `R t`, in product coordinates. -/
def dilate (R : Scale) (φ : 𝓢(Space, ℂ)) (t : Momentum) : ℂ := φ (WithLp.toLp 2 (R.val • t))

theorem continuous_dilate (R : Scale) (φ : 𝓢(Space, ℂ)) : Continuous (dilate R φ) :=
  φ.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_const_smul R.val))

/-- The rescaled support does not reach the boundary of the unit cell. -/
def Fits (R : Scale) (φ : 𝓢(Space, ℂ)) : Prop :=
  ∀ t : Momentum, (∃ i, 1/2 ≤ |t i|) → dilate R φ t = 0

theorem summable_sample (R : Scale) (f : RealTest) :
    Summable fun x : Site => ‖f (samplePoint R x)‖ := by
  have h := summable_norm_sample (N := 1) R (directionTest (EuclideanSpace.single 0 1) f)
  simpa only [directionTest_apply, norm_smul, EuclideanSpace.single, PiLp.norm_single,
    norm_one, mul_one] using h

theorem summable_wave (R : Scale) (φ : 𝓢(Space, ℂ)) :
    Summable fun x : Site => ‖wave φ (samplePoint R x)‖ := by
  refine ((summable_sample R (part Complex.reCLM φ)).add
    (summable_sample R (part Complex.imCLM φ))).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  exact Complex.norm_le_abs_re_add_abs_im _

theorem integral_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) :
    (∫ t : Momentum, f (WithLp.toLp 2 t)) = ∫ p, f p := by
  have h : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.measurableEmbedding
  exact (PiLp.volume_preserving_toLp (Fin 3)).integral_comp h f

theorem coefficient_dilate (R : Scale) (φ : 𝓢(Space, ℂ)) (z : Site) :
    coefficient (dilate R φ) z = ((R.val ^ 3)⁻¹ : ℝ) * wave φ (samplePoint R z) := by
  let H (p : Space) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪p, WithLp.toLp 2 (samplePoint R z)⟫_ℝ)
    * Complex.I)) • φ p
  have he (t : Momentum) : turn (-z) t * dilate R φ t = H (WithLp.toLp 2 (R.val • t)) := by
    simp only [H, turn, dilate, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial, Pi.smul_apply, samplePoint, Pi.neg_apply]
    congr 2
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hR : (R.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R.property.ne'
    field_simp
  rw [coefficient]
  simp only [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun t : Momentum => H (WithLp.toLp 2 t)) R.val
    (hR := R.property.le), integral_toLp, wave_apply, SchwartzMap.fourier_coe, Real.fourier_eq',
    Module.finrank_fin_fun, Complex.real_smul]

/-- The lattice sum synthesizes the profile at every momentum of the cell. -/
theorem hasSum_wave {R : Scale} {φ : 𝓢(Space, ℂ)} (h : Fits R φ) {t : Momentum} (ht : t ∈ cell) :
    HasSum (fun z : Site => wave φ (samplePoint R z) * turn z t)
      ((R.val ^ 3 : ℝ) * dilate R φ t) := by
  have hR : ((R.val ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 R.property.ne')
  have hs : Summable (coefficient (dilate R φ)) := by
    simp only [funext (coefficient_dilate R φ)]
    exact (summable_wave R φ).of_norm.mul_left _
  have hsum := (hasSum_turn (continuous_dilate R φ) h hs ht).mul_left ((R.val ^ 3 : ℝ) : ℂ)
  refine hsum.congr_fun fun z => ?_
  rw [coefficient_dilate, Complex.ofReal_inv]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
