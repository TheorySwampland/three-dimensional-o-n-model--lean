module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Estimate
import Mathlib.Tactic

/-! A uniform L² comparison with the reference law controls the mesh
error. The comparison is only used for the measurable extension by zero
outside the bounded centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Filter

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {n : ℕ} (G : Graph N V E)

def Square (b D : ℝ) (ν : Measure (World N V E (2*n))) : Prop :=
  ∀ {F : World N V E (2*n) → ℝ}, Measurable F →
    Integrable (fun x => F x ^ 2) (G.law (2*n) (Ito.size b n)) →
    Integrable F ν ∧ (∫ x, |F x| ∂ν) ≤ D * Real.sqrt (∫ x, F x ^ 2 ∂G.law (2*n) (Ito.size b n))

theorem eventual_error (a : E → ℝ) {b K R D ε : ℝ} (w : Difference.Window b K R)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure (World N V E (2*n))),
      (∀ᵐ ω ∂ν, Flow.Bounded K ω.1) → Square G b D ν →
      (∫ ω, |Flow.error G a ω.1 b n ω.2| ∂ν) ≤ ε := by
  let δ := ε / (D + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hc : D * δ ≤ ε := by
    have he : δ * (D + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hd,he]
  filter_upwards [eventually_gt_atTop 0,
    Flow.eventually_restricted G a w.hb w.hK8 (sq_pos_of_pos hd)] with n hn he ν hq hu
  have hm := Flow.measurable_restricted G a w.hb w.hK8 hn
  have hr := (hu hm he.mem.integrable_sq).2
  have hi : (∫ ω, |Flow.error G a ω.1 b n ω.2| ∂ν) =
      ∫ ω, |Flow.restricted G a b K n ω| ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hq] with ω hω
    rw [Flow.restricted_eq G a b hω]
  rw [hi]
  exact hr.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hd.le,he.le⟩) hD).trans hc)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
