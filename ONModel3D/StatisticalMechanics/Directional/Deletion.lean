module

public import ONModel3D.StatisticalMechanics.Directional.OneSite
public import ONModel3D.StatisticalMechanics.Directional.Factor
import Mathlib.Tactic.FieldSimp

/-! Disintegrate the weighted finite-volume expectation at one spin.
After this spin is read its value supplies exactly the new exterior
endpoints of the deleted graph. See ising-ii/random.md, lines 95–112. -/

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

def pinned (U : Finset Site) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (F : SpinConfiguration N → ℝ) (i : Site) (s : Spin N) :=
  M.mean (U.erase i) z (pin b i s) (Function.update σ i s) F

theorem prior_pinned (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) (s : Spin N) :
    prior (U.erase i) (Function.update σ i s) (fun τ => M.factor U z b τ * F τ) =
      (Real.exp (β * fieldSum U b i s) * M.prob s (z i)) *
        prior (U.erase i) (Function.update σ i s)
          (fun τ => M.factor (U.erase i) z (pin b i s) τ * F τ) := by
  rw [prior,prior,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  let τ := fillRegion (U.erase i) (Function.update σ i s) η
  have he := M.factor_pin hi z b τ s
  have he' : Function.update τ i s = τ :=
    Function.update_eq_self_iff.mpr (by simp [τ,fillRegion])
  rw [he'] at he
  exact (congrArg (· * F τ) he).trans (mul_assoc _ _ _)

theorem slice_pin (hi : i ∈ U) (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N)
    (s : Spin N) :
    M.slice U z b σ i s = (Real.exp (β * fieldSum U b i s) * M.prob s (z i)) *
      M.normal (U.erase i) z (pin b i s) (Function.update σ i s) := by
  rw [M.slice_eq,normal]
  simpa only [mul_one] using M.prior_pinned hi z b σ (fun _ => 1) s

theorem marginal_mean (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (hf : Continuous F) :
    M.mean U z b σ F = ∫ s, M.pinned U z b σ F i s ∂(M.marginal hi z b σ).law.toMeasure := by
  rw [mean,prior_split hi σ (F := fun τ => M.factor U z b τ * F τ)
    ((M.factor_continuous U z b).mul hf),← integral_div,Density.integral]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [M.prior_pinned hi, M.marginal_val, M.slice_pin hi,pinned,mean]
  have h := M.normal_pos (U.erase i) z (pin b i s) (Function.update σ i s)
  field_simp

theorem pinned_update (U : Finset Site) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) (i j : Site) (s : Spin N) :
    M.pinned U z (Function.update b (i,j) s) σ F i = M.pinned U z b σ F i :=
  funext fun x => M.mean_agree z (agrees_pin_update U i j b s x) _ _

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
