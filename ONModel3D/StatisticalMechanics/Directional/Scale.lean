module

public import ONModel3D.StatisticalMechanics.Directional.Posterior

/-! Rescaling local tests in the conditional density estimate of
ising-ii/random.md, lines 112–114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem mean_mem (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) {a b₀ : ℝ}
    (h : ∀ x, F x ∈ Set.Icc a b₀) : M.mean U z b σ F ∈ Set.Icc a b₀ := by
  have hp := M.normal_pos U z b σ
  have hi {f : SpinConfiguration N → ℝ} (hc : Continuous f) :
      Integrable (fun η => f (fillRegion U σ η)) (reference N U) :=
    (hc.comp (continuous_fill U σ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw := M.factor_continuous U z b
  have ht := hi (hw.mul hf)
  rw [mean, Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  unfold normal prior
  constructor
  · rw [mul_comm a, ← integral_mul_const]
    exact integral_mono ((hi hw).mul_const a) ht
      (fun _ => mul_le_mul_of_nonneg_left (h _).1 (M.factor_pos U z b _).le)
  · rw [mul_comm b₀, ← integral_mul_const]
    exact integral_mono ht ((hi hw).mul_const b₀)
      (fun _ => mul_le_mul_of_nonneg_left (h _).2 (M.factor_pos U z b _).le)

theorem mean_scale (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (r : ℝ) (F : SpinConfiguration N → ℝ) :
    M.mean U z b σ (fun x => r * F x) = r * M.mean U z b σ F := by
  unfold mean prior
  rw [← mul_div_assoc, ← integral_const_mul]
  exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _))

theorem mean_difference {U S : Finset Site} {z : M.Record} {b b' : Boundary N}
    {σ : SpinConfiguration N} {d : ℝ}
    (h : ∀ f : SpinConfiguration N → ℝ, Continuous f → DependsOn f (S : Set Site) →
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → |M.mean U z b σ f - M.mean U z b' σ f| ≤ d)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hF : DependsOn F (S : Set Site))
    {r : ℝ} (hr : 0 < r) (hf' : ∀ x, F x ∈ Set.Icc 0 r) :
    |M.mean U z b σ F - M.mean U z b' σ F| ≤ r * d := by
  have hrange (x : SpinConfiguration N) : r⁻¹ * F x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (hf' x).1 hr.le, (div_le_one hr).mpr (hf' x).2⟩
  have ht := h (fun x => r⁻¹ * F x) (continuous_const.mul hf)
    (fun _ _ he => congrArg (r⁻¹ * ·) (hF he)) hrange
  rw [M.mean_scale, M.mean_scale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)] at ht
  exact (inv_mul_le_iff₀ hr).mp ht

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
