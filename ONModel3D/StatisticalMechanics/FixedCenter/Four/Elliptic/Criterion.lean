module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Image

/-! Extending the bound on the images to a centered observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Filter
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  [IsProbabilityMeasure μ] {A : ι → (ι → ℝ) → ℝ} {ρ F : (ι → ℝ) → ℝ}

theorem Density.variance_of_harmonic (d : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hc : ∀ f, LocalSq f → Integrable (fun x => ρ x * f x^2) → Harmonic A f →
      ∃ c : ℝ, ∀ᵐ x, f x = c) (hF : MemLp F 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, F x * L ρ A ψ x ∂μ)^2 ≤ B * ∫ x, (L ρ A ψ x)^2 ∂μ) :
    ∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ ≤ B := by
  let m := ∫ y, F y ∂μ
  let G (x) := F x - m
  have hg : MemLp G 2 μ := hF.sub (memLp_const m)
  have hi := hF.integrable (by norm_num)
  have hz : ∫ x, G x ∂μ = 0 := by
    simp only [G, integral_sub hi (integrable_const m), integral_const, probReal_univ,
      one_smul, m, sub_self]
  let v := hg.toLp G
  have hv : ⇑v =ᵐ[μ] G := hg.coeFn_toLp
  have hm := d.centered_mem ha hc (v := v) ((integral_congr_ae hv).trans hz)
  have hs : IsClosed {u : Lp ℝ 2 μ | (inner ℝ v u)^2 ≤ B * ‖u‖^2} :=
    isClosed_le ((continuous_const.inner (𝕜 := ℝ) continuous_id).pow 2)
      (continuous_const.mul (continuous_id.norm.pow 2))
  have hp : (image μ ρ ha : Set (Lp ℝ 2 μ)) ⊆ {u | (inner ℝ v u)^2 ≤ B * ‖u‖^2} := by
    rintro u ⟨ψ,hψ,hk,hu⟩
    have ht : MemLp (L ρ A ψ) 2 μ := (Lp.memLp u).ae_eq hu
    have he : ∫ x, G x * L ρ A ψ x ∂μ = ∫ x, F x * L ρ A ψ x ∂μ := by
      simp only [G, sub_mul]
      rw [integral_sub (show Integrable (fun x => F x * L ρ A ψ x) μ from hF.integrable_mul ht)
        ((ht.integrable (by norm_num)).const_mul m), integral_const_mul,
        d.integral_L ha hψ hk, mul_zero, sub_zero]
    change (inner ℝ v u)^2 ≤ B * ‖u‖^2
    rw [inner_eq hv hu, norm_sq_eq hu, he]
    exact h ψ hψ hk
  have hh : (inner ℝ v v)^2 ≤ B * ‖v‖^2 := closure_minimal hp hs hm
  rw [real_inner_self_eq_norm_sq, sq (‖v‖^2)] at hh
  change ∫ x, G x ^ 2 ∂μ ≤ B
  rw [← norm_sq_eq hv]
  rcases (sq_nonneg ‖v‖).eq_or_lt with h0 | h0
  · rwa [← h0]
  exact le_of_mul_le_mul_right hh h0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
