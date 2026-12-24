module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The macroscopic sum of a family with a budget against a family which is
small on average. The sum tends to zero when the gain of the second family is
larger than the loss in the budget of the first one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open scoped Topology ENNReal

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {p q θ δ : ℝ} {M : ℕ}
  {F K : ℕ → Site → SpinConfiguration N → ℝ}

/-- The average of order q over the box of radius M R is at most C R ^ (-δ). -/
def IsLight (ν : ProbabilityMeasure (SpinConfiguration N)) (q δ : ℝ) (M : ℕ)
    (K : ℕ → Site → SpinConfiguration N → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ R : ℕ in atTop,
    (∀ x ∈ box (M * R), MemLp (K R x) (ENNReal.ofReal q) ν.toMeasure) ∧
      (∑ x ∈ box (M * R), ∫ σ, |K R x σ| ^ q ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤ C * (R:ℝ) ^ (-δ)

/-- The Hölder inequality for a sum over sites and an expectation. -/
theorem sum_integral_le (hpq : p.HolderConjugate q) (s : Finset Site)
    {f g : Site → SpinConfiguration N → ℝ}
    (hf : ∀ x ∈ s, MemLp (f x) (ENNReal.ofReal p) ν.toMeasure)
    (hg : ∀ x ∈ s, MemLp (g x) (ENNReal.ofReal q) ν.toMeasure) :
    ∑ x ∈ s, ∫ σ, |f x σ * g x σ| ∂ν.toMeasure ≤
      (∑ x ∈ s, ∫ σ, |f x σ| ^ p ∂ν.toMeasure) ^ (1 / p) *
        (∑ x ∈ s, ∫ σ, |g x σ| ^ q ∂ν.toMeasure) ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h0 (r : ℝ) (h : SpinConfiguration N → ℝ) : 0 ≤ ∫ σ, |h σ| ^ r ∂ν.toMeasure :=
    integral_nonneg fun _ => by positivity
  refine (Finset.sum_le_sum fun x hx => ?_).trans ((Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (f := fun x => (∫ σ, |f x σ| ^ p ∂ν.toMeasure) ^ (1 / p))
    (g := fun x => (∫ σ, |g x σ| ^ q ∂ν.toMeasure) ^ (1 / q))
    (fun x _ => Real.rpow_nonneg (h0 p _) _) fun x _ => Real.rpow_nonneg (h0 q _) _).trans_eq ?_)
  · simp only [abs_mul]
    exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall fun _ => abs_nonneg _)
      (.of_forall fun _ => abs_nonneg _) (hf x hx).abs (hg x hx).abs
  · have h (r : ℝ) (hr : 0 < r) (h : SpinConfiguration N → ℝ) :
        ((∫ σ, |h σ| ^ r ∂ν.toMeasure) ^ (1 / r)) ^ r = ∫ σ, |h σ| ^ r ∂ν.toMeasure := by
      rw [← Real.rpow_mul (h0 r h), one_div_mul_cancel hr.ne', Real.rpow_one]
    simp only [h p hp, h q hq]

/-- A family with a budget against a light family. -/
theorem tendsto_product (hpq : p.HolderConjugate q) (hθ : θ / p < δ / q) (hF : Budget ν p θ F)
    (hK : IsLight ν q δ M K) : Tendsto (fun R : ℕ =>
      (∑ x ∈ box (M * R), ∫ σ, |F R x σ * K R x σ| ∂ν.toMeasure) / (R:ℝ) ^ (1/2 : ℝ))
        atTop (𝓝 0) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨C, hC⟩ := hF M
  obtain ⟨C', hC'⟩ := hK
  let c := |C| ^ (1 / p) * |C'| ^ (1 / q)
  have hlim : Tendsto (fun R : ℕ => c * (R:ℝ) ^ (θ / p - δ / q)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
    have h1 := h.const_mul c
    rw [mul_zero] at h1
    refine h1.congr fun R => ?_
    simp only [Function.comp_apply, neg_sub]
  refine squeeze_zero' (.of_forall fun R => div_nonneg (Finset.sum_nonneg fun x _ =>
    integral_nonneg fun σ => abs_nonneg _) (by positivity)) ?_ hlim
  filter_upwards [hC, hC', eventually_ge_atTop 1] with R h1 h2 hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let a := (R:ℝ) ^ (5/2 : ℝ)
  have ha : 0 < a := by positivity
  let s := box (M * R)
  let A := ∑ x ∈ s, ∫ σ, |a * F R x σ| ^ p ∂ν.toMeasure
  let B := ∑ x ∈ s, ∫ σ, |K R x σ| ^ q ∂ν.toMeasure
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => integral_nonneg fun σ => by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => integral_nonneg fun σ => by positivity
  have hA : A ≤ |C| * (R:ℝ) ^ (3 + θ) := by
    have h3 := h1.2
    rw [div_le_iff₀ (by positivity)] at h3
    have e : A = ∑ x ∈ s, ∫ σ, ((R:ℝ) ^ (5/2 : ℝ) * |F R x σ|) ^ p ∂ν.toMeasure := by
      simp only [A, a, abs_mul, abs_of_pos ha]
    rw [e, Real.rpow_add hR0, show (R:ℝ) ^ (3:ℝ) = (R:ℝ) ^ 3 from Real.rpow_natCast _ 3]
    refine h3.trans ?_
    rw [mul_assoc, mul_comm ((R:ℝ) ^ θ)]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB : B ≤ |C'| * (R:ℝ) ^ (3 - δ) := by
    have h3 := h2.2
    rw [div_le_iff₀ (by positivity)] at h3
    rw [sub_eq_add_neg, Real.rpow_add hR0,
      show (R:ℝ) ^ (3:ℝ) = (R:ℝ) ^ 3 from Real.rpow_natCast _ 3]
    refine h3.trans ?_
    rw [mul_assoc, mul_comm ((R:ℝ) ^ (-δ))]
    exact mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
  have h4 := sum_integral_le hpq s (f := fun x σ => a * F R x σ) (g := K R)
    (fun x hx => (h1.1 x hx).const_mul a) h2.1
  have e1 : ∑ x ∈ s, ∫ σ, |a * F R x σ * K R x σ| ∂ν.toMeasure =
      a * ∑ x ∈ s, ∫ σ, |F R x σ * K R x σ| ∂ν.toMeasure := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [mul_assoc, abs_mul, abs_of_pos ha]
  rw [e1] at h4
  have h5 : a * ∑ x ∈ s, ∫ σ, |F R x σ * K R x σ| ∂ν.toMeasure ≤
      (|C| * (R:ℝ) ^ (3 + θ)) ^ (1 / p) * (|C'| * (R:ℝ) ^ (3 - δ)) ^ (1 / q) :=
    h4.trans (mul_le_mul (Real.rpow_le_rpow hA0 hA (by positivity))
      (Real.rpow_le_rpow hB0 hB (by positivity)) (by positivity) (by positivity))
  have h6 : (|C| * (R:ℝ) ^ (3 + θ)) ^ (1 / p) * (|C'| * (R:ℝ) ^ (3 - δ)) ^ (1 / q) =
      c * (R:ℝ) ^ (θ / p - δ / q) * (a * (R:ℝ) ^ (1/2 : ℝ)) := by
    rw [Real.mul_rpow (abs_nonneg _) (by positivity), Real.mul_rpow (abs_nonneg _) (by positivity),
      ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le]
    have h7 : (R:ℝ) ^ ((3 + θ) * (1 / p)) * (R:ℝ) ^ ((3 - δ) * (1 / q)) =
        (R:ℝ) ^ (θ / p - δ / q) * (a * (R:ℝ) ^ (1/2 : ℝ)) := by
      simp only [a]
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1
      have h8 := hpq.inv_add_inv_eq_one
      linear_combination 3 * h8
    calc _ = |C| ^ (1 / p) * |C'| ^ (1 / q) *
          ((R:ℝ) ^ ((3 + θ) * (1 / p)) * (R:ℝ) ^ ((3 - δ) * (1 / q))) := by ring
      _ = _ := by rw [h7]; simp only [c]; ring
  rw [h6] at h5
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (h5.trans_eq ?_) ha
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
