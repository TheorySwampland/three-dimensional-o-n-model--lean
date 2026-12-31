module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one linear relation among four projected words simultaneously
at all exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Filter Finset
open Letter.Period.Magnetic.Germ (WeakBound)

def Limited (γ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C, ∀ᶠ n in atTop, |γ^n * f n| ≤ C

namespace Limited

variable {γ t x : ℝ} {f : ℕ → ℝ}

theorem mul (h : Limited γ f) (x : ℝ) : Limited γ (fun n => x * f n) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨|x| * C,?_⟩
  filter_upwards [hC] with n hn
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem zero (ht : 1 < γ*t) (h : Limited γ (fun n => t^n*x)) : x = 0 := by
  by_contra hx
  obtain ⟨C,hC⟩ := h
  obtain ⟨n,hn,he⟩ := (hC.and
    ((tendsto_pow_atTop_atTop_of_one_lt ht).eventually (eventually_gt_atTop (C/|x|)))).exists
  rw [← mul_assoc,← mul_pow,abs_mul] at hn
  exact ((div_lt_iff₀ (abs_pos.mpr hx)).mp he).not_ge
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hn)

theorem constant (hγ : 1 < γ) (h : Limited γ (fun _ => x)) : x = 0 :=
  zero (t := 1) (by rwa [mul_one]) (by simpa only [one_pow,one_mul] using h)

theorem weak (h : Limited γ f) : WeakBound (fun n => γ^n • f n) := by
  intro μ
  obtain ⟨C,hC⟩ := h.mul (μ 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  let g := fun n : ℕ => |γ^n * (μ 1 * f n)|
  refine ⟨max C (∑ i ∈ range N, g i),fun n => ?_⟩
  have he : μ (γ^n • f n) = γ^n * (μ 1 * f n) := by
    have hμ := map_smul μ (f n) (1:ℝ)
    rw [smul_eq_mul,mul_one,smul_eq_mul] at hμ
    rw [map_smul,smul_eq_mul,hμ,mul_comm (μ 1)]
  rw [he]
  rcases lt_or_ge n N with hn|hn
  · exact le_max_of_le_right (single_le_sum (f := g) (fun _ _ => abs_nonneg _) (mem_range.mpr hn))
  exact le_max_of_le_left (hN n hn)

end Limited

theorem relation {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (h : Module.finrank ℝ U ≤ 3) (x : Fin 4 → U) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∑ i, c i • x i = 0 := by
  let T : (Fin 4 → ℝ) →ₗ[ℝ] U := ∑ i,
    (LinearMap.proj i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).smulRight (x i)
  by_contra! hn
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).mpr (fun y hy => ?_)
    by_contra he
    exact hn y he (by simpa only [T,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply] using hy)
  have hb := (LinearMap.finrank_le_finrank_of_injective hi).trans h
  norm_num at hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
