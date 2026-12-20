module

public import ONModel3D.StatisticalMechanics.Directional.Posterior
public import ONModel3D.StatisticalMechanics.Directional.Density

/-! Normalize the continuous one-site marginal on the spin sphere. The
two forms of its numerator permit both a deleted-site calculation and
a conditional estimate before integration. See ising-ii/random.md,
lines 68–73 and 101–112. -/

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

def slice (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (i : Site) (s : Spin N) :=
  prior (U.erase i) σ (fun τ => M.factor U z b (Function.update τ i s))

theorem prior_update (U : Finset Site) (σ : SpinConfiguration N) (i : Site)
    (s : Spin N) (H : SpinConfiguration N → ℝ) :
    prior (U.erase i) σ (fun τ => H (Function.update τ i s)) =
      prior (U.erase i) (Function.update σ i s) H := by
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  refine congrArg H ?_
  funext j
  by_cases h : j = i
  · subst j
    simp [fillRegion]
  · rw [Function.update_of_ne h]
    simp only [fillRegion, Function.update_of_ne h]

theorem slice_eq (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (i : Site) (s : Spin N) :
    M.slice U z b σ i s = prior (U.erase i) (Function.update σ i s) (M.factor U z b) :=
  prior_update U σ i s _

theorem slice_pos (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (i : Site) (s : Spin N) : 0 < M.slice U z b σ i s := by
  rw [M.slice_eq]
  exact prior_pos _ _ (M.factor_continuous U z b) (M.factor_pos U z b)

theorem slice_continuous (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (i : Site) :
    Continuous (M.slice U z b σ i) := by
  have h : M.slice U z b σ i =
      fun s => prior (U.erase i) (Function.update σ i s) (M.factor U z b) :=
    funext (M.slice_eq U z b σ i)
  rw [h]
  exact continuous_prior _ (continuous_const.update i continuous_id)
    (F := fun _ => M.factor U z b) ((M.factor_continuous U z b).comp continuous_snd)

theorem integral_slice (hi : i ∈ U) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :
    (∫ s, M.slice U z b σ i s ∂sphereLaw N) = M.normal U z b σ := by
  rw [normal,prior_split hi σ (M.factor_continuous U z b)]
  exact integral_congr_ae (ae_of_all _ (M.slice_eq U z b σ i))

def marginal (hi : i ∈ U) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) :
    Density (sphereLaw N) where
  val s := M.slice U z b σ i s / M.normal U z b σ
  continuous := (M.slice_continuous U z b σ i).div_const _
  pos s := div_pos (M.slice_pos _ _ _ _ _ s) (M.normal_pos _ _ _ _)
  total := by
    rw [integral_div, M.integral_slice hi, div_self (M.normal_pos U z b σ).ne']

theorem marginal_val (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (s : Spin N) :
    (M.marginal hi z b σ).val s = M.slice U z b σ i s / M.normal U z b σ := rfl

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
