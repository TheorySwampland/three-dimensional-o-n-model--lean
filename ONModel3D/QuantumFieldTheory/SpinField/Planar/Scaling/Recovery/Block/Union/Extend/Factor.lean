module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-! Mean-square comparison after multiplication by an interior
indicator and summation over the finite records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {f g u v : ℕ → Ξ → ℝ} {F G U V : Ξ → ℝ}

/-- Mean-square convergence on the coupling. -/
def Match (ρ : Measure Ξ) (f : ℕ → Ξ → ℝ) (F : Ξ → ℝ) : Prop :=
  Tendsto (fun n => ∫ ξ, (f n ξ - F ξ)^2 ∂ρ) atTop (𝓝 0)

theorem Match.congr (h : Match ρ f F)
    (he : ∀ᶠ n in atTop, f n =ᵐ[ρ] g n) (hE : F =ᵐ[ρ] G) :
    Match ρ g G := by
  refine Tendsto.congr' ?_ h
  filter_upwards [he] with n hn
  refine integral_congr_ae ?_
  filter_upwards [hn, hE] with ξ h₁ h₂
  exact congrArg₂ (fun x y : ℝ => (x-y)^2) h₁ h₂

private theorem error {x y a b C : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ C) :
    (x * y - a * b)^2 ≤ 2 * ((y - b)^2 + C^2 * (x - a)^2) := by
  have hl : (x * (y-b))^2 ≤ (y-b)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_abs x).symm.trans_le
      (pow_le_one₀ (abs_nonneg x) hx))
  have hr : (b * (x-a))^2 ≤ C^2 * (x-a)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_abs b).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg b) hb _)) (sq_nonneg _)
  linarith only [hl, hr, sq_nonneg (x * (y-b) - b * (x-a))]

/-- The first factor is an indicator of an interior bit string. Only
the limiting second factor needs a deterministic bound. -/
theorem Match.mul (hf : Match ρ f F) (hg : Match ρ g G)
    (hi : ∀ n, MemLp (f n) 2 ρ) (hi' : MemLp F 2 ρ)
    (hj : ∀ n, MemLp (g n) 2 ρ) (hj' : MemLp G 2 ρ)
    (hb : ∀ n ξ, |f n ξ| ≤ 1) {C : ℝ} (hC : ∀ᵐ ξ ∂ρ, |G ξ| ≤ C) :
    Match ρ (fun n ξ => f n ξ * g n ξ) (fun ξ => F ξ * G ξ) := by
  unfold Match at *
  have ht := (hg.add (hf.const_mul (C^2))).const_mul (2:ℝ)
  rw [mul_zero, zero_add, mul_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have h₁ : Integrable (fun ξ => (g n ξ - G ξ)^2) ρ := ((hj n).sub hj').integrable_sq
  have h₂ : Integrable (fun ξ => (f n ξ - F ξ)^2) ρ := ((hi n).sub hi').integrable_sq
  dsimp only
  rw [← integral_const_mul, ← integral_add h₁ (h₂.const_mul (C^2)), ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((h₁.add (h₂.const_mul _)).const_mul _) (hC.mono fun ξ hξ => error (hb n ξ) hξ)

theorem sum {J : Type} [Fintype J] {f : J → ℕ → Ξ → ℝ} {g : J → Ξ → ℝ}
    (hf : ∀ j n, MemLp (f j n) 2 ρ) (hg : ∀ j, MemLp (g j) 2 ρ)
    (h : ∀ j, Match ρ (f j) (g j)) :
    Match ρ (fun n ξ => ∑ j, f j n ξ) (fun ξ => ∑ j, g j ξ) := by
  unfold Match at *
  have ht := (tendsto_finsetSum Finset.univ (fun j _ => h j)).const_mul
    ((Finset.univ : Finset J).card : ℝ)
  rw [Finset.sum_const_zero, mul_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have hi (j) : Integrable (fun ξ => (f j n ξ - g j ξ)^2) ρ :=
    ((hf j n).sub (hg j)).integrable_sq
  dsimp only
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (.of_forall fun ξ => ?_)
  simp only [← Finset.sum_sub_distrib]
  exact sq_sum_le_card_mul_sum_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
