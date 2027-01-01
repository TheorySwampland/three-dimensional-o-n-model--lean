module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Mean
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum one parent comparison at a time. At the smallest actual radius the field is bounded by a local moment. The remaining highest-degree fee forms a geometric sum in the radius index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset

variable {n N : ℕ} {p A M D H : ℝ}

theorem descend (hp : 0 ≤ p) (hp' : p < 1) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (u : ℝ) (E : ℕ → ℝ)
    (ht : |u - E n| ≤ A + (H * D) * p^n)
    (hs : ∀ i < n, |E (i+1) - E i| ≤ A + (H * D) * p^i)
    (h₀ : |E 0| ≤ M) :
    |u| ≤ (n+1:ℝ)*A + M + (H * D) * (1-p)⁻¹ := by
  have hx : u = (u - E n) + (∑ i ∈ range n, (E (i+1) - E i)) + E 0 := by
    rw [sum_range_sub]
    ring
  have he : ∑ i ∈ range (n+1), p^i ≤ (1-p)⁻¹ := by
    rw [← Nat.Ico_zero_eq_range]
    simpa only [pow_zero,one_div] using geom_sum_Ico_le_of_lt_one (m := 0) (n := n+1) hp hp'
  rw [hx]
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ht ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun i hi => hs i (mem_range.mp hi)))))) h₀) ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  rw [sum_range_succ] at he
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hH hD)]

theorem recover_band {I : Type} [Fintype I] (v : I → ℝ)
    (hp : 0 ≤ p) (hp' : p < 1) (hA : 0 ≤ A) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hsmall : H * (1-p)⁻¹ ≤ 1/2)
    (h : ∀ z, ∃ n ≤ N, ∃ E : ℕ → ℝ,
      |v z - E n| ≤ A + H * ‖v‖ * p^n ∧
      (∀ i < n, |E (i+1) - E i| ≤ A + H * ‖v‖ * p^i) ∧ |E 0| ≤ M) :
    ‖v‖ ≤ 2 * ((N+1:ℝ) * A + M) := by
  apply absorb_half _ (by positivity)
  intro z
  obtain ⟨n,hn,E,ht,hs,h₀⟩ := h z
  refine (descend hp hp' hH (norm_nonneg v) (v z) E ht hs h₀).trans ?_
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n:ℝ) ≤ N) hA
  linarith only [hl,mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
