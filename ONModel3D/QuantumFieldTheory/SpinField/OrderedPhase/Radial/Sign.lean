module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.SignBlock
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-! The Boolean direction of embedding/association/longitudinal.md, lines 33–38,
and continuity/small.md, lines 35, 68–70 and 87–92. The product prior contributes
a constant factor to the partition function that cancels in every expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

def signDir (b : Bool) : ℝ × ℝ := (sign b, 0)

theorem continuous_signDir : Continuous signDir := continuous_of_discreteTopology

theorem pair_signDir_self (b : Bool) : pair (signDir b) (signDir b) = 1 := by
  cases b <;> simp [pair, signDir, sign]

variable {V E : Type}

theorem triple_signDir (i j k : V) : triple signDir i j k = edge signDir i k := by
  funext z
  simp only [triple, edge, pair, signDir, zero_mul, add_zero]
  have hs : sign (z j) * sign (z j) = 1 := by
    simpa only [pair, signDir, zero_mul, add_zero] using pair_signDir_self (z j)
  rw [mul_assoc (2 : ℝ), mul_assoc (sign (z i)), ← mul_assoc (sign (z j)), hs]
  ring

variable [Fintype V] [DecidableEq V]

private theorem face_sign (i : V) : face signDir i = monomial (Pi.single i 1) :=
  funext fun z => (sign_single i z).symm

private theorem edge_sign (i j : V) :
    edge signDir i j = monomial (Pi.single i 1 + Pi.single j 1) := by
  funext z
  simp only [edge, pair, signDir, zero_mul, add_zero, monomial_add, sign_single]

private theorem word_sign {F : (V → Bool) → ℝ} (hF : Word signDir F) :
    ∃ p, F = monomial p := by
  cases hF with
  | face i => exact ⟨_, face_sign i⟩
  | edge i j => exact ⟨_, edge_sign i j⟩
  | triple i j k => exact ⟨_, (triple_signDir i j k).trans (edge_sign i k)⟩

private theorem integral_sign_uniform (F : (V → Bool) → ℝ) :
    (∫ z, F z ∂Measure.pi fun _ => uniformOn (Set.univ : Set Bool)) =
      (1/2 : ℝ) ^ Fintype.card V * ∑ z, F z := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ]
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_div]

variable [Fintype E] (x y : E → V)

private theorem factor_signDir (J : E → ℝ) (h : V → ℝ) (u : V → I) (z : V → Bool) :
    factor signDir x y J h u z =
      boltzmann Finset.univ (signCharge x y) (strength x y J h u) z := by
  simp only [factor, boltzmann, Fintype.sum_sum_type, signCharge, strength,
    Sum.elim_inl, Sum.elim_inr, sign_bond, sign_single, edge, pair, signDir, zero_mul,
    add_zero, face]

theorem normalizer_signDir (J : E → ℝ) (h : V → ℝ) (u : V → I) :
    normalizer (uniformOn (Set.univ : Set Bool)) signDir x y J h u =
      (1/2 : ℝ) ^ Fintype.card V * signZ x y J h u := by
  rw [normalizer, integral_sign_uniform]
  simp only [factor_signDir, signZ, numerator, monomial_zero, mul_one]

theorem average_signDir (J : E → ℝ) (h : V → ℝ) (p : V → ℕ) :
    average (uniformOn (Set.univ : Set Bool)) signDir x y J h (monomial p) =
      signMean x y J h p := by
  funext u
  rw [average, normalizer_signDir, integral_sign_uniform,
    mul_div_mul_left _ _ (show (1/2 : ℝ) ^ Fintype.card V ≠ 0 by positivity)]
  simp only [factor_signDir, signMean, expectation, numerator, signZ, mul_comm (monomial p _)]

theorem sign_direction {J : E → ℝ} {h : V → ℝ} (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    Direction (uniformOn (Set.univ : Set Bool)) signDir x y J h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hz := blockPartition_signZ x y hJ hh
    rw [show normalizer (uniformOn (Set.univ : Set Bool)) signDir x y J h =
      fun u => (1/2 : ℝ) ^ Fintype.card V * signZ x y J h u from
        funext (normalizer_signDir x y J h)]
    refine ⟨continuous_const.mul hz.continuous, fun u => mul_pos (by positivity) (hz.pos u),
      fun u v => ?_⟩
    rw [mul_mul_mul_comm _ (signZ x y J h u), mul_mul_mul_comm _ (signZ x y J h (u ⊓ v))]
    exact mul_le_mul_of_nonneg_left (hz.lattice u v) (by positivity)
  · intro F hF
    obtain ⟨p, rfl⟩ := word_sign hF
    rw [average_signDir]
    exact continuous_signMean x y J h p
  · intro F hF
    obtain ⟨p, rfl⟩ := word_sign hF
    rw [average_signDir]
    exact monotone_signMean x y hJ hh p
  · intro F hF
    obtain ⟨p, rfl⟩ := word_sign hF
    rw [average_signDir]
    exact signMean_mem x y hJ hh p
  · intro F hF i u
    obtain ⟨p, rfl⟩ := word_sign hF
    rw [face_sign, show monomial p * monomial (Pi.single i 1) =
      monomial (p + Pi.single i 1) from funext fun z => (monomial_add _ _ z).symm,
      average_signDir, average_signDir, average_signDir]
    exact signMean_mul_le x y hJ hh p _ u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
