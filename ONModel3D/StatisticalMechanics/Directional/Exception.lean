module

public import ONModel3D.StatisticalMechanics.Directional.OneSite
public import ONModel3D.StatisticalMechanics.Directional.Aggregate
public import ONModel3D.StatisticalMechanics.Directional.Factor
public import ONModel3D.StatisticalMechanics.Directional.Ratio

/-! The error bound survives integration over all unobserved neighboring
spins. This is the uniformity after conditioning in ising-ii/random.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}

theorem slice_le (hb : 0 ≤ β) (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) :
    (∫ s in (M.good (z i))ᶜ, M.slice U z b σ i s ∂sphereLaw N) ≤
      M.alpha * M.normal U z b σ := by
  rw [← M.integral_slice hi]
  let H := fun (τ : SpinConfiguration N) s => M.factor U z b (Function.update τ i s)
  have hc : Continuous (Function.uncurry H) :=
    (M.factor_continuous U z b).comp (continuous_update (A := fun _ : Site => Spin N) i)
  refine aggregate (U.erase i) σ hc _ ?_
  intro τ
  simp only [H,M.factor_exposure hi,integral_const_mul]
  rw [mul_left_comm M.alpha]
  exact mul_le_mul_of_nonneg_left (M.leak_local hb U b i τ (z i))
    (mul_nonneg (Real.exp_pos _).le (M.likelihood_pos _ _ _).le)

theorem marginal_leak (hb : 0 ≤ β) (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) :
    (M.marginal hi z b σ).law.toMeasure.real (M.good (z i))ᶜ ≤ M.alpha := by
  rw [Density.mass]
  simp only [M.marginal_val,integral_div]
  exact (div_le_iff₀ (M.normal_pos U z b σ)).mpr (M.slice_le hb hi z b σ)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
