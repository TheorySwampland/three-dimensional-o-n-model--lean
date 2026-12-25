module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Moments of edge sums of the lattice spins under the law with pendants,
from the Gaussian domination of the differences, critical-state/work/moderate.md,
sections two and three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_const_mul mean_mono mean_add mean_const)
open scoped InnerProductSpace

variable {N : ℕ+} {β C : ℝ} {F : Spin N → ℝ} {ψ : Spin N → ℝ} {k : ℕ}

/-- A weighted sum of the differences of a one-site reading across the edges. -/
def slope (F : Spin N → ℝ) (g : DyadicTorus k × Fin 3 → ℝ) (η : DyadicTorus k → Spin N) : ℝ :=
  ∑ e, g e * (F (η e.1) - F (η (Large.target (dyadicProjection k) e)))

/-- The torus action with a common one-site term at the pendants. -/
abbrev common (β : ℝ) (ψ : Spin N → ℝ) (k : ℕ) : (Vertex (DyadicTorus k) → Spin N) → ℝ :=
  attach (Large.action β (dyadicProjection k)) fun _ => ψ


theorem continuous_common (hψ : Continuous ψ) : Continuous (common β ψ k) :=
  continuous_attach (Large.Response.continuous_action β _) fun _ => hψ

theorem continuous_slope (hF : Continuous F) (g : DyadicTorus k × Fin 3 → ℝ) :
    Continuous (slope F g) :=
  continuous_finsetSum _ fun e _ => ((hF.comp (continuous_apply e.1)).sub
    (hF.comp (continuous_apply (Large.target (dyadicProjection k) e)))).const_mul (g e)

theorem integral_exp_slope_le (hD : Dominated β F C) (hF : Continuous F) (hψ : Continuous ψ)
    (g : DyadicTorus k × Fin 3 → ℝ) :
    ∫ σ, Real.exp (slope F g fun x => σ (.inl x)) * Real.exp (common β ψ k σ)
        ∂prior (Vertex (DyadicTorus k)) N ≤
      Real.exp (C * ∑ e, g e ^ 2) * partition (common β ψ k) := by
  have hA := Large.Response.continuous_action (N := N) β (dyadicProjection k)
  have h := hD k ⟨weigh ψ, continuous_weigh hψ⟩ (weigh_pos hψ) g
  have h1 := integral_attach (G := fun _ => (1:ℝ)) hA (fun _ : DyadicTorus k => hψ)
    continuous_const
  simp only [one_mul] at h1
  rw [integral_attach (G := fun η => Real.exp (slope F g η)) hA (fun _ => hψ)
    (continuous_slope hF g).rexp, partition, h1]
  simp only [mul_assoc]
  exact h

theorem mean_exp_slope_le (hD : Dominated β F C) (hF : Continuous F) (hψ : Continuous ψ)
    (g : DyadicTorus k × Fin 3 → ℝ) :
    mean (common β ψ k) (fun σ => Real.exp (slope F g fun x => σ (.inl x))) ≤
      Real.exp (C * ∑ e, g e ^ 2) :=
  (div_le_iff₀ (LeeYang.partition_pos (continuous_common hψ))).mpr
    (integral_exp_slope_le hD hF hψ g)

theorem sq_le_exp_add (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.exp_pos x]
  rw [← sq_abs]
  linarith [abs_nonneg x]

theorem mean_slope_sq_le (hC : 0 < C) (hD : Dominated β F C) (hF : Continuous F)
    (hψ : Continuous ψ) (g : DyadicTorus k × Fin 3 → ℝ) :
    mean (common β ψ k) (fun σ => (slope F g fun x => σ (.inl x)) ^ 2) ≤
      12 * C * ∑ e, g e ^ 2 := by
  have hH := continuous_common (β := β) (k := k) hψ
  have hG : 0 ≤ ∑ e, g e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hG.eq_or_lt with h0 | h0
  · have hz (e) : g e = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm e (Finset.mem_univ e))
    simp [slope, hz, mean_const hH]
  let G := ∑ e, g e ^ 2
  let t := (Real.sqrt (C * G))⁻¹
  have hCG : 0 < C * G := mul_pos hC h0
  have ht : t ^ 2 * (C * G) = 1 := by
    rw [inv_pow, Real.sq_sqrt hCG.le, inv_mul_cancel₀ hCG.ne']
  have hs (r : ℝ) (hr : r ^ 2 = t ^ 2) :
      mean (common β ψ k) (fun σ => Real.exp (r * slope F g fun x => σ (.inl x))) ≤ 3 := by
    have h := mean_exp_slope_le hD hF hψ fun e => r * g e
    have he : C * ∑ e, (r * g e) ^ 2 = 1 := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, hr, ← ht]
      ring
    rw [he] at h
    have hl (η : DyadicTorus k → Spin N) : slope F (fun e => r * g e) η = r * slope F g η := by
      simp only [slope, Finset.mul_sum, mul_assoc]
    simp only [hl] at h
    exact h.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hc (r : ℝ) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      Real.exp (r * slope F g fun x => σ (.inl x)) :=
    (((continuous_slope hF g).comp continuous_lattice).const_mul r).rexp
  have hm : mean (common β ψ k) (fun σ => t ^ 2 * (slope F g fun x => σ (.inl x)) ^ 2) ≤ 12 := by
    refine (mean_mono hH ((((continuous_slope hF g).comp continuous_lattice).pow 2).const_mul _)
      (G := fun σ => 2 * (Real.exp (t * slope F g fun x => σ (.inl x)) +
        Real.exp (-t * slope F g fun x => σ (.inl x))))
      (((hc t).add (hc (-t))).const_mul 2) fun σ => ?_).trans ?_
    · have h := sq_le_exp_add (t * slope F g fun x => σ (.inl x))
      rw [mul_pow, ← neg_mul] at h
      exact h
    · rw [mean_const_mul, mean_add _ (hc t) (hc (-t)) hH]
      linarith [hs t rfl, hs (-t) (neg_sq t)]
  rw [mean_const_mul] at hm
  have h1 := mul_le_mul_of_nonneg_right hm hCG.le
  calc _ = t ^ 2 * mean (common β ψ k) (fun σ => (slope F g fun x => σ (.inl x)) ^ 2) *
        (C * G) := by rw [mul_right_comm, ht, one_mul]
    _ ≤ 12 * (C * G) := h1
    _ = _ := (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
