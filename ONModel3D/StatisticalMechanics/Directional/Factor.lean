module

public import ONModel3D.StatisticalMechanics.Directional.Posterior
public import ONModel3D.StatisticalMechanics.Directional.Pin
public import ONModel3D.StatisticalMechanics.Directional.Exposure

/-! Factor the posterior weight at a specified site, ising-ii/random.md,
lines 68–73 and 95–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {U : Finset Site} {i : Site}

theorem likelihood_update (hi : i ∈ U) (z : M.Record) (σ : SpinConfiguration N) (s : Spin N) :
    M.likelihood U z (Function.update σ i s) = M.prob s (z i) * M.likelihood (U.erase i) z σ := by
  rw [likelihood, ← Finset.mul_prod_erase U _ hi, Function.update_self, likelihood]
  refine congrArg (M.prob s (z i) * ·) (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem factor_pin (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (s : Spin N) :
    M.factor U z b (Function.update σ i s) =
      (Real.exp (β * fieldSum U b i s) * M.prob s (z i)) *
        M.factor (U.erase i) z (pin b i s) σ := by
  rw [factor, factor, energy_pin hi, mul_add, Real.exp_add, M.likelihood_update hi]
  ac_rfl

theorem factor_exposure (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (s : Spin N) :
    M.factor U z b (Function.update σ i s) =
      (Real.exp (β * residual U b i σ) * M.likelihood (U.erase i) z σ) *
        (Real.exp (β * exposure U b i σ s) * M.prob s (z i)) := by
  rw [factor, energy_exposure hi, mul_add, Real.exp_add, M.likelihood_update hi]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
