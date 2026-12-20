module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Pass from finitely many labelled occurrences to the exponential.
Repeated terms retain distinct indices until the polynomial theorem
has been applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Filter MeasureTheory
open scoped Topology

theorem norm_approximant (z : ℂ) (n : ℕ) :
    ‖(1 + z / n)^n‖ ≤ Real.exp ‖z‖ := by
  have h := norm_add_le (1 : ℂ) (z / n)
  rw [norm_one,norm_div,Complex.norm_natCast] at h
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h n).trans
    (Real.one_add_div_pow_le_exp (by exact le_trans (neg_nonpos.mpr (by positivity)) (norm_nonneg _)))

variable {Ω κ : Type} [Fintype κ]

theorem integral_product_limit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : κ → Ω → ℂ) (hf : ∀ k, Continuous (f k)) :
    Tendsto (fun n : ℕ => ∫ ω, ∏ k, (1 + f k ω / n)^n ∂μ) atTop
      (𝓝 (∫ ω, Complex.exp (∑ k, f k ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => ∏ k, Real.exp ‖f k ω‖) ?_ ?_ ?_ ?_
  · intro n
    have hc : Continuous (fun ω => ∏ k, (1 + f k ω / n)^n) := by
      apply continuous_finsetProd
      intro k _
      exact (continuous_const.add ((hf k).div_const _)).pow n
    exact hc.aestronglyMeasurable
  · exact (continuous_finsetProd _ fun k _ => (hf k).norm.rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_approximant _ _
  · apply Eventually.of_forall
    intro ω
    rw [Complex.exp_sum]
    exact tendsto_finsetProd _ fun k _ => Complex.tendsto_one_add_div_pow_exp (f k ω)

namespace Term

variable {V : Type} [Fintype V] (G : κ → Term V) (w : V → Profile)

theorem ray_power (hg : ∀ k, (G k).Admissible)
    (n : ℕ) (hn : ∀ k, (n : ℝ)⁻¹ * (G k).cap ≤ 1) :
    RayBound (fun t : ℝ => (∫ ω, ∏ k, (1 + reading t ω (G k) / n)^n ∂productLaw w).re) := by
  have h := ray_polynomial (fun j : κ × Fin n => G j.1) w (fun j => hg j.1)
    (s := (n : ℝ)⁻¹) (by positivity) (fun j => hn j.1)
  have he (z : ℂ) : 1 + (↑((n : ℝ)⁻¹) : ℂ) * z = 1 + z / n := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast,mul_comm,div_eq_mul_inv]
  simpa only [Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,he] using h

theorem ray_exp (hg : ∀ k, (G k).Admissible) :
    RayBound (fun t : ℝ =>
      (∫ ω, Complex.exp (∑ k, reading t ω (G k)) ∂productLaw w).re) := by
  apply RayBound.of_tendsto (l := atTop (α := ℕ))
    (f := fun n (t : ℝ) => (∫ ω, ∏ k, (1 + reading t ω (G k) / n)^n ∂productLaw w).re)
  · have hh : ∀ᶠ n : ℕ in atTop, ∀ k, (n : ℝ)⁻¹ * (G k).cap ≤ 1 := by
      apply eventually_all.mpr
      intro k
      have ht := (tendsto_const_nhds (x := (G k).cap)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
      rw [mul_comm,← div_eq_mul_inv]
      exact le_of_lt hn
    exact hh.mono fun n hn => ray_power G w hg n hn
  · intro t _
    exact (Complex.continuous_re.tendsto _).comp
      (integral_product_limit (productLaw w) (fun k ω => reading t ω (G k))
        (fun k => continuous_reading t _))

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
