module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignAverage
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two odd transverse coordinates in longitudinal-zero/short.md, line 15.
The remaining factor is fixed along the two sign orbits. Multiplying
the four-coordinate product by either nonnegative weight yields the two
sides of the absolute value estimate, also at coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {N : ℕ+} {e i j : Fin N} {F : Spin N → ℝ}

def signReading (i j : Fin N) (F : Spin N → ℝ) (s : Spin N) : ℝ :=
  s.val i * s.val j * F s

theorem continuous_signReading (i j : Fin N) (hF : Continuous F) :
    Continuous (signReading i j F) := by
  have hc (k : Fin N) : Continuous (fun s : Spin N => s.val k) :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtypeVal
  exact ((hc i).mul (hc j)).mul hF

variable {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}

theorem integral_fieldLaw_coord_zero (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (a : T) :
    (∫ η, (η a).val i ∂(fieldLaw β π e H).toMeasure) = 0 := by
  refine integral_fieldLaw_zero_of_flip β π H hei hei false true
    (F := fun η => (η a).val i) fun η => ?_
  simp [flipSites, doubleFlip_apply, sign]

theorem integral_signReading_zero (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (hej : e ≠ j) (hij : i ≠ j)
    (hinv : ∀ u v s, F (doubleFlip i j u v s) = F s) (a : T) :
    (∫ η, signReading i j F (η a) ∂(fieldLaw β π e H).toMeasure) = 0 := by
  refine integral_fieldLaw_zero_of_flip β π H hei hej false true
    (F := fun η => signReading i j F (η a)) fun η => ?_
  simp [signReading, flipSites, doubleFlip_first hij, doubleFlip_second hij, hinv, sign]

theorem integral_signReading_le [DecidableEq T] (hβ : 0 ≤ β) (π : Site →+ T) (H : ℝ)
    (hei : e ≠ i) (hej : e ≠ j) (hij : i ≠ j) (hF : Continuous F) (hb : ∀ s, |F s| ≤ 1)
    (hinv : ∀ u v s, F (doubleFlip i j u v s) = F s) (a b : T) :
    |∫ η, signReading i j F (η a) * signReading i j F (η b) ∂(fieldLaw β π e H).toMeasure| ≤
      ∫ η, fourSigns i j a b η ∂(fieldLaw β π e H).toMeasure := by
  let G (η : T → Spin N) := signReading i j F (η a) * signReading i j F (η b)
  have hG : Continuous G := ((continuous_signReading i j hF).comp (continuous_apply a)).mul
    ((continuous_signReading i j hF).comp (continuous_apply b))
  let μ := (fieldLaw β π e H).toMeasure
  have h₁ : Integrable (fourSigns i j a b) μ :=
    (continuous_fourSigns i j a b).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable G μ := hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (c : ℝ) (hc : |c| ≤ 1) :
      0 ≤ (∫ η, fourSigns i j a b η ∂μ) - c * ∫ η, G η ∂μ := by
    rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul c)]
    refine integral_fieldLaw_nonneg_of_flips β π H hei hej
      (F := fun η => fourSigns i j a b η - c * G η)
      ((continuous_fourSigns i j a b).sub (hG.const_mul c)) fun η => ?_
    have hpos : 0 ≤ 1 - c * (F (η a) * F (η b)) := by
      apply sub_nonneg.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have hu := mul_le_mul (hb (η a)) (hb (η b)) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul hc hu (by positivity) zero_le_one
    refine (mul_nonneg hpos (orbit_four_nonneg π hβ hij η a b)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp only [G, signReading, fourSigns, flipSites, hinv]
    ring
  change |∫ η, G η ∂μ| ≤ ∫ η, fourSigns i j a b η ∂μ
  rw [abs_le]
  constructor
  · linarith only [h (-1) (by simp)]
  · linarith only [h 1 (by simp)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
