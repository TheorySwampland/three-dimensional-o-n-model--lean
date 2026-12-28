module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Threshold
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Ring

/-! Transfer of the full-window moment to a good-input cutoff at the
specified retention rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open Plan.Scale

variable {μ π ν : State} {T D C : Finset Site} {g : SpinConfiguration 2 → Fin 2 → ℝ}
    {β E : ℝ} {p : ℕ}

/-- Moment transfer uses the actual exterior law only once. It need not
be the free reference used to form the two densities. -/
theorem budget_moment (hπ : Updates β T π) (μ : State) (D C : Finset Site)
    (hg : ∀ i, Continuous fun τ => g τ i) (hp : Even p) :
    (∫ σ, budget β μ T D C g σ ^ p ∂π.toMeasure) ≤
      ∫ τ, error β μ D C g τ ^ p ∂π.toMeasure := by
  have he := continuous_error β μ D C hg
  have hi : Integrable (fun τ => error β μ D C g τ ^ p) π.toMeasure :=
    (he.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hπ.integral hi]
  have hj : Integrable (fun σ => budget β μ T D C g σ ^ p) π.toMeasure :=
    ((continuous_budget β μ T D C hg).pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply integral_mono hj (hπ.integrable hi)
  intro σ
  exact (hp.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow p).continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (he.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((he.pow p).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem budget_tail (hπ : Updates β T π) (μ : State) (D C : Finset Site)
    (hg : ∀ i, Continuous fun τ => g τ i) (hp : Even p) (he : 0 < E) :
    π.toMeasure.real {σ | E < budget β μ T D C g σ} ≤
      (∫ τ, error β μ D C g τ ^ p ∂π.toMeasure) / E ^ p := by
  have hi : Integrable (fun σ => budget β μ T D C g σ ^ p) π.toMeasure :=
    ((continuous_budget β μ T D C hg).pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [le_div_iff₀' (pow_pos he p)]
  refine le_trans ?_ (budget_moment hπ μ D C hg hp)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (pow_nonneg he.le p)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => hp.pow_nonneg _) hi _)
  exact fun _ h => pow_le_pow_left₀ he.le (le_of_lt h) p

def cost (ν : State) (l d : ℕ) :=
  (amplitude ν d / amplitude ν l) ^ 2 * (axial ν l / axial ν d)

variable {α L N h x K : ℝ} {r : ℕ}

theorem cost_nonneg (hν : IsFreeBoundaryState betaChi ν) (l d : ℕ) :
    0 ≤ cost ν l d :=
  mul_nonneg (sq_nonneg _) (div_nonneg (NonGaussian.Threshold.axial_nonneg hν _)
    (NonGaussian.Threshold.axial_nonneg hν _))

theorem cost_limit (t : Level ν α L N h r x) :
    cost ν (trialRadius r N α h x) (wallRadius r N α h x) / limit ν α N h r x ≤
      N ^ (-(epsilon α * h) / 4) := by
  rw [div_le_iff₀ (limit_pos t), limit]
  refine t.full_bound.trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add t.pos]
  congr 2
  ring

/-- Passing from the full loss to its parent average still gives an
arbitrary power of the quarter-step saving on the bad inputs. -/
theorem exceptional (t : Level ν α L N h r x) (hπ : Updates betaChi T π)
    (hg : ∀ i, Continuous fun τ => g τ i) (hp : Even p) (hK : 0 ≤ K)
    (he : (∫ τ, error betaChi μ D C g τ ^ p ∂π.toMeasure) ≤
      (K * cost ν (trialRadius r N α h x) (wallRadius r N α h x)) ^ p) :
    π.toMeasure.real {σ | limit ν α N h r x < budget betaChi μ T D C g σ} ≤
      K ^ p * N ^ (-(epsilon α * h) / 4 * p) := by
  refine (budget_tail hπ μ D C hg hp (limit_pos t)).trans ?_
  refine (div_le_div_of_nonneg_right he (pow_pos (limit_pos t) p).le).trans ?_
  rw [← div_pow, mul_div_assoc, Real.rpow_mul_natCast t.pos.le, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hK (div_nonneg (cost_nonneg t.growth.free _ _)
    (limit_pos t).le)) (mul_le_mul_of_nonneg_left (cost_limit t) hK) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
