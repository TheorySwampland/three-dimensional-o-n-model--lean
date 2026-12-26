module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Replica
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Reference
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Symmetry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis

/-! Splitting the overlap into two quadratic readings. Rotating both copies
by an eighth of a turn interchanges the real and imaginary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open MeasureTheory PhaseDiagram
open LeeYang (mean)
open Large.Angle (mean_action action_eq_exchange)
open Large.Charge (rotateLayer mean_rotated)
open QuantumFieldTheory.SpinField.Critical (planeRotation planeRotation_first planeRotation_second)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {a b : Fin N} {β : ℝ}

def second (a b : Fin N) (s : Spin N) : ℝ := s.val a ^ 2 - s.val b ^ 2

def imaginary (a b : Fin N) (s : Spin N) : ℝ := 2 * s.val a * s.val b

theorem continuous_second (a b : Fin N) : Continuous (second a b) :=
  (((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).pow 2).sub
    (((EuclideanSpace.proj b).continuous.comp continuous_subtypeVal).pow 2)

theorem continuous_imaginary (a b : Fin N) : Continuous (imaginary a b) :=
  (((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).const_mul 2).mul
    ((EuclideanSpace.proj b).continuous.comp continuous_subtypeVal)

theorem coupled_eq (a b : Fin N) (x y : Spin N) :
    coupled a b x y = second a b x * second a b y + imaginary a b x * imaginary a b y := by
  simp [coupled, coord, second, imaginary, sq]
  ring

theorem fourth_eq (a b : Fin N) (s : Spin N) :
    fourth a b s = s.val a ^ 4 + s.val b ^ 4 - 6 * s.val a ^ 2 * s.val b ^ 2 := by
  rw [fourth, show coord a b s ^ 4 = (coord a b s ^ 2) ^ 2 by ring]
  simp [coord, sq]
  ring

/-- An eighth turn of the spin plane. -/
def eighth (hab : a ≠ b) := planeRotation hab (Real.pi / 4)

theorem second_eighth (hab : a ≠ b) (s : Spin N) :
    second a b (rotateSpin (eighth hab) s) = imaginary a b s := by
  change planeRotation hab _ s.val a ^ 2 - planeRotation hab _ s.val b ^ 2 = _
  rw [planeRotation_first, planeRotation_second, Real.cos_pi_div_four, Real.sin_pi_div_four,
    imaginary]
  linear_combination (s.val a * s.val b) * Real.sq_sqrt zero_le_two

theorem dominated_second (hβ : 0 < β) (a b : Fin N) :
    PolynomialField.Dominated β (second a b) := by
  let P (i : Fin N) := PolynomialField.monomial (fun _ : Fin 2 => i)
  have hp (i : Fin N) : PolynomialField.Dominated β (P i) :=
    PolynomialField.dominated_monomial hβ _
  have hc (i : Fin N) : Continuous (P i) := PolynomialField.continuous_monomial _
  have he (i : Fin N) (s : Spin N) : P i s = s.val i ^ 2 := by
    rw [show P i s = ∏ _ : Fin 2, s.val i from rfl, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h := (hp a).add ((hp b).smul (-1)) (hc a) ((hc b).const_mul _)
  simp only [he, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- Convexity of the exponential on a common probability space. -/
theorem integral_exp_add_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F G : X → ℝ} {L : ℝ} (hF : Continuous F) (hG : Continuous G)
    (h₁ : (∫ x, Real.exp (2 * F x) ∂μ) ≤ L) (h₂ : (∫ x, Real.exp (2 * G x) ∂μ) ≤ L) :
    (∫ x, Real.exp (F x + G x) ∂μ) ≤ L := by
  have hi {H : X → ℝ} (hH : Continuous H) :
      Integrable (fun x => (1 / 2) * Real.exp (2 * H x)) μ :=
    (((hH.const_mul 2).rexp).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (x : X) : Real.exp (F x + G x) ≤
      1 / 2 * Real.exp (2 * F x) + 1 / 2 * Real.exp (2 * G x) := by
    rw [show F x + G x = 1 / 2 * (2 * F x) + 1 / 2 * (2 * G x) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  refine (integral_mono ((hF.add hG).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hi hF).add (hi hG)) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi hF) (hi hG), integral_const_mul, integral_const_mul]
  linarith only [h₁, h₂]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
