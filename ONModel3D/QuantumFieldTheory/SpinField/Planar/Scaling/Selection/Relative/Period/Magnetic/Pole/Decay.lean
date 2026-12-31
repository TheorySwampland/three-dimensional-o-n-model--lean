module

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Decay

/-! Exponential bounds for the tail of the implicit period equation. The marked kernel contracts faster than the allowed growth of the formal powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open scoped Classical

variable {ι σ J : Type} [CommRing J] [Algebra ℝ J]

def Decays (K : ℕ → Matrix σ ι J) : Prop :=
  ∀ i j (μ : Dual ℝ J), ∃ C ≥ (0:ℝ), ∀ n, |μ (K n i j)| ≤ C * (1/4:ℝ)^n

theorem Decays.cost {K : ℕ → Matrix σ ι J} (h : Decays K) : FiniteCost K := by
  intro i j μ
  obtain ⟨C,_,hC⟩ := h i j μ
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left C) fun n => ?_
  rw [Real.norm_eq_abs]
  exact hC n

def Uniform (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ n k, |f n k| ≤ C * (1/4)^n * (1/2)^k

theorem uniform_sum {f : ι → ℕ → ℕ → ℝ} [Fintype ι] (h : ∀ i, Uniform (f i)) :
    Uniform (fun n k => ∑ i, f i n k) := by
  unfold Uniform at h
  choose C hC h₁ using h
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC i, fun n k => ?_⟩
  rw [sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h₁ i n k)

theorem Uniform.limit {f : ℕ → ℕ → ℝ} (h : Uniform f) :
    Tendsto (fun n => ∑' k, f n k) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := h
  have ht (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    have ht₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).const_mul C).mul_const ((1/2:ℝ)^k)
    rw [mul_zero,zero_mul] at ht₀
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact h n k) ht₀)
  have hb : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ C * (1/2)^k := by
    refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_eq_abs]
    refine (h n k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C) ht hb

theorem uniform_mul {a b : ℕ → ℝ}
    (ha : ∃ C ≥ 0, ∀ n, |a n| ≤ C * (1/4:ℝ)^n)
    (hb : ∃ C, ∀ n, |(1/2:ℝ)^n * b n| ≤ C) :
    Uniform (fun n k => a (k+n) * b k) := by
  obtain ⟨C,hC,ha⟩ := ha
  obtain ⟨D,hb⟩ := hb
  have hD := (abs_nonneg _).trans (hb 0)
  refine ⟨C*D,mul_nonneg hC hD,fun n k => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (hb k) (by positivity : 0 ≤ C * (1/4:ℝ)^n * (1/2)^k)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (1/2:ℝ)^k)] at hh
  rw [pow_add,show (1/4:ℝ)^k = (1/2:ℝ)^k * (1/2:ℝ)^k by rw [← mul_pow]; norm_num]
  convert hh using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
