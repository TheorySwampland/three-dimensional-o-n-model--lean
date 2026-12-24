module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite combinations of functions with known square norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open Mark (Axes)
open Color (shade Disintegrates)
open scoped ENNReal

section Norm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {a b c : ℝ}

/-- A measurable function with square norm at most `b`. -/
structure Fits (μ : Measure X) (f : X → ℝ) (b : ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  nonneg : 0 ≤ b
  bound : eLpNorm f 2 μ ≤ ENNReal.ofReal b

theorem Fits.add (hf : Fits μ f a) (hg : Fits μ g b) : Fits μ (fun x => f x + g x) (a + b) where
  measurable := hf.measurable.add hg.measurable
  nonneg := add_nonneg hf.nonneg hg.nonneg
  bound := (eLpNorm_add_le one_le_two).trans
    ((add_le_add hf.bound hg.bound).trans_eq (ENNReal.ofReal_add hf.nonneg hg.nonneg).symm)

theorem Fits.const_mul (hf : Fits μ f a) (c : ℝ) : Fits μ (fun x => c * f x) (|c| * a) where
  measurable := hf.measurable.const_mul c
  nonneg := mul_nonneg (abs_nonneg _) hf.nonneg
  bound := by
    have h := eLpNorm_const_smul c f 2 μ
    refine (le_of_eq h).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_right hf.bound _

theorem fits_zero : Fits μ (fun _ => (0:ℝ)) 0 :=
  ⟨aestronglyMeasurable_const, le_rfl, by simp⟩

theorem Fits.sum {I : Type*} {s : Finset I} {f : I → X → ℝ} {a : I → ℝ}
    (h : ∀ i ∈ s, Fits μ (f i) (a i)) : Fits μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fits_zero (μ := μ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Fits.mono (hf : Fits μ f a) (h : a ≤ b) : Fits μ f b :=
  ⟨hf.measurable, hf.nonneg.trans h, hf.bound.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem Fits.of_abs_le (hg : Fits μ g b) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ g x) : Fits μ f b :=
  ⟨hf, hg.nonneg, (eLpNorm_mono_ae_real hf h).trans hg.bound⟩

theorem Fits.sq_lintegral_le (hf : Fits μ f a) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (a ^ 2) := by
  have h1 := hf.bound
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.measurable] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (show (0:ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, inv_mul_cancel₀, ENNReal.rpow_one] at h2
  rwa [← ENNReal.ofReal_pow hf.nonneg] at h2

theorem Fits.root_lintegral_le (hf : Fits μ f a) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1/2 : ℝ) ≤ ENNReal.ofReal a := by
  refine (ENNReal.rpow_le_rpow hf.sq_lintegral_le (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hf.nonneg]

end Norm

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f : SpinConfiguration N → ℝ}

theorem fits_root (hβ : 0 ≤ β) (hd : Disintegrates β 0 E ν) (hf : Continuous f) :
    Fits (shade E ν).toMeasure (root β E f) √(∫ σ, f σ ^ 2 ∂ν.toMeasure) :=
  ⟨(measurable_root hβ hf).aestronglyMeasurable, Real.sqrt_nonneg _, (eLpNorm_root hβ hd hf).le⟩

/-- Increasing weights with a summable inverse. -/
theorem sq_layer_le {I : Type*} (X : Finset I) (t : ℕ → I → ℝ) (J : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {a : I → ℝ} {A δ : ℝ} (ha : ∀ x ∈ X, 0 ≤ a x ∧
      a x ≤ A * (∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x + δ)) :
    ∑ x ∈ X, a x ^ 2 ≤ 2 * A ^ 2 *
      (2 * ∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) * ∑ x ∈ X, t j x ^ 2 + X.card * δ ^ 2) := by
  have hb (j : ℕ) : 0 ≤ ((2:ℝ) ^ j) ^ (-(q:ℝ)) := Real.rpow_nonneg (by positivity) _
  have hs : ∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) ≤ 2 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      ((summable_geometric_two).sum_le_tsum _ (fun j _ => by positivity) |>.trans_eq tsum_geometric_two)
    have h1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    refine (Real.rpow_le_rpow_of_exponent_le h1 (y := -(q:ℝ)) (z := -1) (by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      linarith only [this])).trans_eq ?_
    rw [Real.rpow_neg_one, one_div, inv_pow]
  have hx (x : I) (hx : x ∈ X) : a x ^ 2 ≤ 2 * A ^ 2 *
      (2 * ∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x ^ 2 + δ ^ 2) := by
    let s := ∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x
    have h1 : s ^ 2 ≤ 2 * ∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x ^ 2 := by
      have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range J)
        (f := fun j => ((2:ℝ) ^ j) ^ (-(q:ℝ)))
        (g := fun j => ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x ^ 2)
        (r := fun j => ((2:ℝ) ^ j) ^ (-(q:ℝ)) * t j x) (fun j _ => hb j)
        (fun j _ => mul_nonneg (hb j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
      exact h2.trans (mul_le_mul_of_nonneg_right hs
        (Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (sq_nonneg _)))
    obtain ⟨h0, h3⟩ := ha x hx
    have h4 : a x ^ 2 ≤ (A * (s + δ)) ^ 2 := pow_le_pow_left₀ h0 h3 2
    refine h4.trans ?_
    rw [mul_pow, mul_comm 2 (A^2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
    nlinarith [sq_nonneg (s - δ)]
  refine (Finset.sum_le_sum hx).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
