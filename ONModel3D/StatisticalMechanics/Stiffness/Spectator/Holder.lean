module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Soup
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Hölder's inequality with the exponents four and four thirds, for integrals,
for sums and for the gas of letters -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory

theorem rpow_quarter {x y z : ℝ≥0∞} (h : x ^ 4 ≤ y * z ^ 3) :
    x ≤ y ^ (1/4 : ℝ) * z ^ (3/4 : ℝ) := by
  have h1 := ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
  norm_num at h1
  exact h1

theorem lintegral_fourth {X : Type*} [MeasurableSpace X] (ν : Measure X) {f g k : X → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hk : AEMeasurable k ν) (h : ∀ x, f x ^ 4 ≤ g x * k x ^ 3) :
    (∫⁻ x, f x ∂ν) ^ 4 ≤ (∫⁻ x, g x ∂ν) * (∫⁻ x, k x ∂ν) ^ 3 := by
  have hp : (4:ℝ).HolderConjugate (4/3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp (hg.pow_const (1/4 : ℝ)) (hk.pow_const (3/4 : ℝ))
  have e1 (x : X) : (g x ^ (1/4 : ℝ)) ^ (4:ℝ) = g x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have e2 (x : X) : (k x ^ (3/4 : ℝ)) ^ (4/3:ℝ) = k x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [e1, e2] at h1
  have h2 := (lintegral_mono fun x => rpow_quarter (h x)).trans h1
  calc
    _ ≤ ((∫⁻ x, g x ∂ν) ^ (1/4 : ℝ) * (∫⁻ x, k x ∂ν) ^ (1/(4/3) : ℝ)) ^ 4 :=
      pow_le_pow_left' h2 4
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

theorem tsum_fourth {L : Type*} {f g k : L → ℝ≥0∞} (h : ∀ x, f x ^ 4 ≤ g x * k x ^ 3) :
    (∑' x, f x) ^ 4 ≤ (∑' x, g x) * (∑' x, k x) ^ 3 := by
  let _ : MeasurableSpace L := ⊤
  have : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  simpa only [lintegral_count] using lintegral_fourth (Measure.count (α := L))
    (measurable_from_top (f := g)).aemeasurable (measurable_from_top (f := k)).aemeasurable h

variable {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ ρ₁ ρ₂ : L → ℝ≥0∞} {F F₁ F₂ : A → ℝ≥0∞}

theorem step_fourth (hρ : ∀ l, ρ l ^ 4 ≤ ρ₁ l * ρ₂ l ^ 3) (hF : ∀ m, F m ^ 4 ≤ F₁ m * F₂ m ^ 3)
    (m : A) : step μ ρ F m ^ 4 ≤ step μ ρ₁ F₁ m * step μ ρ₂ F₂ m ^ 3 :=
  tsum_fourth fun l => by
    rw [mul_pow]
    exact (mul_le_mul' (hρ l) (hF _)).trans_eq (by ring)

/-- Hölder's inequality for the gas, in the weights and in the observable. -/
theorem soup_fourth (hρ : ∀ l, ρ l ^ 4 ≤ ρ₁ l * ρ₂ l ^ 3) (hF : ∀ m, F m ^ 4 ≤ F₁ m * F₂ m ^ 3)
    (m : A) : soup μ ρ F m ^ 4 ≤ soup μ ρ₁ F₁ m * soup μ ρ₂ F₂ m ^ 3 := by
  have hi (n : ℕ) (m : A) : (step μ ρ)^[n] F m ^ 4 ≤
      (step μ ρ₁)^[n] F₁ m * (step μ ρ₂)^[n] F₂ m ^ 3 := by
    induction n generalizing m with
    | zero => exact hF m
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact step_fourth hρ ih m
  refine tsum_fourth fun n => ?_
  rw [mul_pow]
  exact (mul_le_mul' le_rfl (hi n m)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
