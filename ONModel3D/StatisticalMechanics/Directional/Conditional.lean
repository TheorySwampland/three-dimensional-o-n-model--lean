module

public import ONModel3D.StatisticalMechanics.Directional.Deletion
public import ONModel3D.StatisticalMechanics.Directional.Local

/-! Averaging the conditional spin density recovers the marginal density.
See ising-ii/random.md, line 112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {U : Finset Site} {i : Site}

theorem marginal_local (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (s : Spin N) :
    (M.marginal hi z b σ).val s = M.mean U z b σ (M.localValue U z b i s) := by
  have he (τ : SpinConfiguration N) :
      (∫ t, M.factor U z b (Function.update τ i t) *
        M.localValue U z b i s (Function.update τ i t) ∂sphereLaw N) =
        M.factor U z b (Function.update τ i s) := by
    let K := Real.exp (β * residual U b i τ) * M.likelihood (U.erase i) z τ
    have hw (t : Spin N) : M.factor U z b (Function.update τ i t) =
        K * M.localTerm U z b i τ t := M.factor_exposure hi z b τ t
    simp only [M.localValue_update, hw, integral_mul_const, integral_const_mul]
    change K * M.localZ U z b i τ * (M.localTerm U z b i τ s / M.localZ U z b i τ) =
      K * M.localTerm U z b i τ s
    rw [mul_assoc, mul_div_cancel₀ _ (M.localZ_pos U z b i τ).ne']
  rw [M.marginal_val, mean, prior_split_rev hi σ
    (F := fun τ => M.factor U z b τ * M.localValue U z b i s τ)
    ((M.factor_continuous U z b).mul (M.localValue_continuous U z b i s))]
  simp only [he, slice]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
