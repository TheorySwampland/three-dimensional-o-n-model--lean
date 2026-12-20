module

public import ONModel3D.StatisticalMechanics.Directional.Deletion
public import ONModel3D.StatisticalMechanics.Directional.Continuity

/-! Read the spins in a window one at a time, conditioning the remaining
sites on the previously read spins. See ising-ii/random.md, line 112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {U S : Finset Site} {i : Site}

def reading (U S : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :=
  prior (U \ S) σ (M.factor U z b) / M.normal U z b σ

theorem reading_pos (U S : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) : 0 < M.reading U S z b σ :=
  div_pos (prior_pos _ _ (M.factor_continuous U z b) (M.factor_pos U z b))
    (M.normal_pos U z b σ)

theorem reading_empty (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) : M.reading U ∅ z b σ = 1 := by
  rw [reading, Finset.sdiff_empty]
  exact div_self (M.normal_pos U z b σ).ne'

theorem reading_step (hi : i ∈ U) (hs : i ∈ S) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) :
    M.reading U S z b σ = (M.marginal hi z b σ).val (σ i) *
      M.reading (U.erase i) (S.erase i) z (pin b i (σ i)) σ := by
  have hn : i ∉ U \ S := fun h => (Finset.mem_sdiff.mp h).2 hs
  have he : prior (U \ S) σ (M.factor U z b) =
      (Real.exp (β * fieldSum U b i (σ i)) * M.prob (σ i) (z i)) *
        prior (U \ S) σ (M.factor (U.erase i) z (pin b i (σ i))) := by
    rw [prior, prior, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    let τ := fillRegion (U \ S) σ η
    have hu : Function.update τ i (σ i) = τ :=
      Function.update_eq_self_iff.mpr (by simp only [τ, fillRegion, dite_eq_right hn])
    exact (congrArg (M.factor U z b) hu.symm).trans (M.factor_pin hi z b τ (σ i))
  have hp := M.normal_pos (U.erase i) z (pin b i (σ i)) σ
  rw [reading, reading, ← Finset.erase_sdiff_distrib, Finset.erase_eq_of_notMem hn, he,
    M.marginal_val, M.slice_pin hi, Function.update_eq_self_iff.mpr rfl,
    div_mul_eq_mul_div, mul_assoc _ (M.normal _ _ _ _), mul_div_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
end
