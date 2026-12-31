module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Cumulant
public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Orthogonal
import Mathlib.Tactic

/-! Pairings on a single periodic box. A frequency equal to its own negative receives both contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open MeasureTheory ProbabilityTheory
open FixedCenter.Large.Spectrum (character)
open Temporal (orthogonal mode_neg)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

def cross (i j : Fin N) (p q : Box L r) (a : ℝ) :=
  (if i = j ∧ p = q then a ^ 2 else 0) + (if i = j ∧ p = -q then a ^ 2 else 0)

private theorem pairing_value (β ρ m t : ℝ) (i j : Fin N) (p q : Box L r) :
    Complex.normSq (∫ σ, mode N L β ρ m r t i p σ * conj (mode N L β ρ m r t j q σ)
        ∂ensemble N L β ρ m r t) +
    Complex.normSq (∫ σ, mode N L β ρ m r t i p σ * mode N L β ρ m r t j q σ
        ∂ensemble N L β ρ m r t) =
      volume L r ^ 2 * cross i j p q (spectrum N L β ρ m r t i (represent L r p)) := by
  have hn := orthogonal β ρ m t i j p (-q)
  simp only [mode_neg, starRingEnd_self_apply] at hn
  rw [orthogonal, hn, cross]
  split_ifs <;> simp only [Complex.normSq_ofReal, map_zero] <;> ring

variable {B : ℝ}
  (hB : ∀ (i j : Fin N) (f g : Box L r → ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |fourth (ensemble N L β ρ m r t) (projection i f) (projection j g)| ≤ B)
include hB

theorem cov_F_F (i j : Fin N) (p q : Box L r) :
    |covariance (F N L β ρ m r t i p) (F N L β ρ m r t j q) (ensemble N L β ρ m r t) -
      cross i j p q (spectrum N L β ρ m r t i (represent L r p))| ≤
      4 * B / volume L r ^ 2 := by
  have hr (k x : Box L r) : |(character k x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_character k x)
  have hi (k x : Box L r) : |(character k x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans_eq (norm_character k x)
  have hh := covariance_normSq (continuous_mode β ρ m t i p) (continuous_mode β ρ m t j q)
    (mode_re β ρ m t i p) (mode_im β ρ m t i p) (mode_re β ρ m t j q) (mode_im β ρ m t j q)
  rw [pairing_value] at hh
  have hv := volume_pos L (NeZero.pos r)
  unfold F
  rw [covariance_fun_div_left, covariance_fun_div_right, ← div_mul_eq_div_div, ← sq,
    div_sub' (pow_ne_zero 2 hv.ne'), hh, abs_div, abs_of_pos (pow_pos hv 2)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |a + b| ≤ B + B :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  rw [show 4 * B = B + B + (B + B) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (h (hB i j _ _ (hr p) (hr q)) (hB i j _ _ (hr p) (hi q)))
    (h (hB i j _ _ (hi p) (hr q)) (hB i j _ _ (hi p) (hi q))))

theorem var_F (i : Fin N) (p : Box L r) :
    variance (F N L β ρ m r t i p) (ensemble N L β ρ m r t) ≤
      2 * spectrum N L β ρ m r t i (represent L r p) ^ 2 + 4 * B / volume L r ^ 2 := by
  have h := (abs_le.mp (cov_F_F hB i i p p)).2
  rw [covariance_self (continuous_F β ρ m t i p).measurable.aemeasurable,
    cross, ite_eq_left ⟨rfl,rfl⟩] at h
  split_ifs at h <;> linarith only [h, sq_nonneg (spectrum N L β ρ m r t i (represent L r p))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
