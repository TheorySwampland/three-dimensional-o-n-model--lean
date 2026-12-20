module

public import ONModel3D.StatisticalMechanics.Directional.Specification
public import ONModel3D.StatisticalMechanics.Directional.Likelihood
public import ONModel3D.StatisticalMechanics.Directional.Variation
import ONModel3D.StatisticalMechanics.CenterKernel.Dual

/-! Fixed-record stability and posterior uniqueness on the full lattice,
ising-ii/random.md, line 112. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {z : M.Record}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {S B : Finset Site}

theorem posterior_tv (hb : 0 ≤ β) (hμ : M.IsPosterior z μ) (hν : M.IsPosterior z ν)
    (hS : S ⊆ B) : CenterKernel.windowTV S μ ν ≤ M.price B S z := by
  refine windowTV_le fun F hd hr => ?_
  let G := M.update B z F
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) : Integrable G ρ.toMeasure :=
    G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (σ τ : SpinConfiguration N) : G σ - G τ ≤ M.price B S z := by
    unfold G
    rw [M.update_apply, M.update_apply, M.mean_independent hS z (exterior τ) τ σ hd]
    exact le_of_abs_le (M.stability_full hb B z (exterior σ) (exterior τ) σ F.continuous hd hr)
  have hu (σ) : G σ ≤ M.price B S z + ∫ τ, G τ ∂ν.toMeasure := by
    rw [← sub_le_iff_le_add']
    have hl := integral_mono (integrable_const (G σ - M.price B S z)) (hi ν)
      (fun τ => sub_le_comm.mp (h σ τ))
    simpa only [integral_const, probReal_univ, one_smul] using hl
  rw [hμ B F, hν B F, sub_le_iff_le_add]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (hi μ) (integrable_const _) hu

def Regular (z : M.Record) : Prop :=
  ∀ S : Finset Site, Tendsto (fun n => M.price (box n) S z) atTop (𝓝 0)

theorem posterior_unique (hb : 0 ≤ β) (hz : M.Regular z)
    (hμ : M.IsPosterior z μ) (hν : M.IsPosterior z ν) : μ = ν := by
  refine ext_of_observe fun S F => ?_
  have hs : CenterKernel.windowTV S μ ν ≤ 0 :=
    ge_of_tendsto (hz S) ((eventually_subset_box S).mono fun _ hS =>
      M.posterior_tv hb hμ hν hS)
  have he := le_antisymm hs (div_nonneg tvDist_nonneg zero_le_two)
  have hf := CenterKernel.test_le_tv S μ ν (observe F)
    (fun _ _ h => congrArg F (funext fun i => h i.val i.property))
  rw [he, mul_zero, abs_nonpos_iff, sub_eq_zero] at hf
  exact hf

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
