module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Perturb
public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Bound
import Mathlib.Tactic.Linarith

/-! For a fixed smoothing level the required pointwise precision
is independent of the representation dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem tolerance (N : ℕ+) (n : ℕ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d : ℕ+) (R : Action N d), IsType R → ∀ (p : GroupO N)
      (f u : H N → ℂ), Continuous f → Continuous u → ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∀ h, ‖f h - z * u h‖ ≤ η) →
      let A := Smoothing.average (Smoothing.kernel N n) R
      ‖K R p 1 f - K R p A f‖ ≤ ε/4 → ‖K R p 1 u - K R p A u‖ ≤ ε/4 →
      ‖K R p 1 f - z * K R p 1 u‖ < ε := by
  obtain ⟨M, hm⟩ := Compression.bound N n
  let η := ε/4 / ((M:ℝ)+1)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η, hp, fun d R hR p f u hf hu z hz he h₁ h₂ => ?_⟩
  have ha : (M:ℝ) * η ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq ?_
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  exact (bridge hR (hm d R hR) hf hu p he hz h₁ h₂).trans_lt
    (by linarith only [ha, hε])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
