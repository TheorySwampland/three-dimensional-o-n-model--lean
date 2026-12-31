module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Remainder
import Mathlib.Tactic.Positivity

/-! The empty choice at every attachment step leaves a test on the
stationary letters. The degree zero term gives its base law.
No division by the probability of a test is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law splice)
open Real (exp)

namespace Letter

variable {X : Type} [Fintype X] {p q : Law X} {ε χ : ℝ}

def Difference (p q : Law X) (ε χ : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
    |p.mean g - q.mean g| ≤ ε * (q.mean g)^χ

theorem zero_test {g : X → ℝ} (hg : ∀ x, g x ∈ Set.Icc 0 1)
    (h : ¬ 0 < q.mean g) : g = fun _ => 0 := by
  funext x
  refine le_antisymm ?_ (hg x).1
  by_contra! hh
  apply h
  exact (mul_pos (q.positive x) hh).trans_le
    (single_le_sum (f := fun z => q.mass z * g z)
      (fun z _ => mul_nonneg (q.positive z).le (hg z).1) (mem_univ x))

theorem Difference.power (h : Difference p q ε χ) (hu : χ ≤ 1) : Power p q (1+ε) χ := by
  intro g hg
  by_cases hp : 0 < q.mean g
  · have ht := Real.rpow_le_rpow_of_exponent_ge hp (q.mean_le (fun z => (hg z).2)) hu
    rw [Real.rpow_one] at ht
    rw [add_mul,one_mul]
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (h g hg))).trans (add_le_add ht le_rfl)
  rw [zero_test hg hp,Law.mean_const,Law.mean_const]
  have he := h (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
  rw [Law.mean_const,Law.mean_const,sub_zero,abs_zero] at he
  rw [add_mul,one_mul]
  exact add_nonneg (Real.rpow_nonneg le_rfl _) he

theorem Difference.close (h : Difference p q ε χ) (he : 0 ≤ ε) (hχ : 0 ≤ χ)
    (g : X → ℝ) (hg : ∀ x, g x ∈ Set.Icc 0 1) : |p.mean g - q.mean g| ≤ ε :=
  (h g hg).trans (mul_le_of_le_one_right he (Real.rpow_le_one
    (q.mean_nonneg (fun x => (hg x).1)) (q.mean_le (fun x => (hg x).2)) hχ))

variable {I A Ω Y : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace Y] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {K : Ω → I → Law A} {q₀ q₁ : Law (I → A)} {κ C a b D r : ℝ}

theorem Base.unchanged (h : Base ν K q₀ κ) (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hc : exp (2*(κ⁻¹*C)*r) ≤ 3/2)
    (terms : ∀ g : (I → A) → ℝ, (∀ w, g w ∈ Set.Icc 0 1) →
      ∃ (μ : ℕ → Measure Y) (T B : ℕ → Y → ℝ),
        (∀ k, Integrable (B k) (μ k)) ∧ (∀ k y, 0 ≤ B k y) ∧
        (∀ k, (∫ y, B k y ∂μ k) ≤ D * (coefficient C n k * r^k)) ∧
        (∀ k y, ∃ (J : Finset I) (w : I → A) (S : Ω → ℝ) (u : ℝ),
          J.card ≤ k ∧
          T k y = (∫ z, (Law.array (K z)).mean (fun v => g (splice J w v)) • S z ∂ν) ∧
          ‖T k y‖ ≤ B k y * exp (-(a*u)) ∧ (∀ z, ‖S z‖ ≤ B k y * exp (b*u))) ∧
        (∫ y, T 0 y ∂μ 0) = q₀.mean g ∧
        HasSum (fun k => ∫ y, T k y ∂μ k) (q₁.mean g)) :
    Difference q₁ q₀ (8*(κ⁻¹*(D*C*((n:ℝ)+1)*r))*
      exp (2*(κ⁻¹*C)*r*((n:ℝ)+1))) (a/(a+b)) := by
  intro g hg
  have hk := h.positive
  by_cases hp : 0 < q₀.mean g
  · obtain ⟨μ,T,B,hi,hn,hw,he,hz,hs⟩ := terms g hg
    have hu := h.remainder hg hp n 0 ha hb hC hD hr hc μ T B hi hn hw
      (by simpa only [zero_add] using he) hs
    simpa only [hz,Real.norm_eq_abs,zero_add,pow_one,Nat.cast_succ] using hu
  rw [zero_test hg hp,Law.mean_const,Law.mean_const,sub_zero,abs_zero]
  positivity

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
