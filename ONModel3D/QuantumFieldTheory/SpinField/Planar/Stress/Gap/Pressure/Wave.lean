module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Focus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
# Positive trigonometric kernels and real Fourier coefficients

For a pair of continuous signed weights the cosine of a relative
character has integral equal to the product of two real coefficients
as soon as the first weight is conjugation invariant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory

variable {V : Type}

abbrev Angles (V : Type) := V → Circle
abbrev Reading (V : Type) := Angles V → ℝ
abbrev JointTest (V : Type) := C(Angles V × Angles V, ℝ)

def EvenReading (A : Reading V) : Prop := ∀ z, A z⁻¹ = A z

def wave (q : XY.Charge V) : JointTest V :=
  ⟨fun p => XY.re (q p.1 / q p.2),
    XY.continuous_re.comp (((map_continuous q).comp continuous_fst).div'
      ((map_continuous q).comp continuous_snd))⟩

theorem wave_one : wave (1 : XY.Charge V) = 1 := by
  ext p
  change XY.re (1 / 1) = 1
  simp [XY.re]

theorem wave_mul (p q : XY.Charge V) :
    wave p * wave q = (1/2 : ℝ) • (wave (p*q) + wave (p/q)) := by
  ext z
  change XY.re (p z.1 / p z.2) * XY.re (q z.1 / q z.2) =
    1/2 * (XY.re ((p z.1 * q z.1) / (p z.2 * q z.2)) +
      XY.re ((p z.1 / q z.1) / (p z.2 / q z.2)))
  rw [← div_mul_div_comm, div_div_div_comm, XY.real_mul,
    XY.real_div (p z.1 / p z.2) (q z.1 / q z.2)]
  ring

variable [Fintype V] {A B : Reading V}

def fourier (A : Reading V) (q : XY.Charge V) : ℝ :=
  ∫ z, XY.re (q z) * A z ∂XY.product V

theorem sine_zero (h : EvenReading A) (q : XY.Charge V) :
    (∫ z, XY.im (q z) * A z ∂XY.product V) = 0 := by
  have hi := integral_inv_eq_self (fun z => XY.im (q z) * A z) (XY.product V)
  have he (z) : XY.im (q z⁻¹) = -XY.im (q z) := by simp [XY.im]
  simp only [h _, he, neg_mul, integral_neg] at hi
  exact neg_eq_self.mp hi

theorem integrable_joint (hA : Continuous A) (hB : Continuous B) (K : JointTest V) :
    Integrable (fun p => K p * (A p.1 * B p.2)) ((XY.product V).prod (XY.product V)) :=
  (K.continuous.mul ((hA.comp continuous_fst).mul (hB.comp continuous_snd))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def mix (hA : Continuous A) (hB : Continuous B) : JointTest V →ₗ[ℝ] ℝ where
  toFun K := ∫ p, K p * (A p.1 * B p.2) ∂(XY.product V).prod (XY.product V)
  map_add' K L := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_joint hA hB K) (integrable_joint hA hB L)
  map_smul' k K := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]

theorem mix_wave (hA : Continuous A) (hB : Continuous B) (he : EvenReading A) (q : XY.Charge V) :
    mix hA hB (wave q) = fourier A q * fourier B q := by
  have hi (f : Circle → ℝ) (hf : Continuous f) :
      Integrable (fun z => f (q z) * A z) (XY.product V) :=
    ((hf.comp (map_continuous q)).mul hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (a : Angles V) :
      (∫ z, wave q (z,a) * (A z * B a) ∂XY.product V) =
        fourier A q * (XY.re (q a) * B a) := by
    have hw (z) : wave q (z,a) * (A z * B a) =
        XY.re (q z) * A z * (XY.re (q a) * B a) +
        XY.im (q z) * A z * (XY.im (q a) * B a) := by
      change XY.re (q z / q a) * _ = _
      rw [XY.real_div]
      ring
    simp only [hw]
    rw [integral_add ((hi _ XY.continuous_re).mul_const _)
      ((hi _ XY.continuous_im).mul_const _), integral_mul_const, integral_mul_const,
      sine_zero he, zero_mul, add_zero]
    rfl
  change (∫ p, wave q p * (A p.1 * B p.2) ∂(XY.product V).prod (XY.product V)) = _
  rw [integral_prod_symm _ (integrable_joint hA hB _)]
  simp only [h, integral_const_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
