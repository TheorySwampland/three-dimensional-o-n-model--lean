module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Tube

/-! A spherical cap estimate for all invariant layer laws, allowing arbitrary radial distributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

open Metric Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → SpinSpace N} {z : SpinSpace N}

theorem Invariant.cap (hinv : Invariant μ F) (hF : Measurable F)
    (hε : 0 < ε) (z : SpinSpace N) (ht : 0 < t) :
    μ.real {s | ε ≤ ‖F s‖ ∧ ‖F s - z‖ ≤ t} ≤ 2^N.val / ε^(N.val - 1) * t^(N.val-1) := by
  by_cases he : ε ≤ ‖z‖ + t
  · refine (measureReal_mono (μ := μ)
      (show {s | ε ≤ ‖F s‖ ∧ ‖F s - z‖ ≤ t} ⊆ {s | ‖F s - z‖ ≤ t}
        from fun _ hx => hx.2)).trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ ht
    rw [mul_assoc _ (ε^_)]
    refine ((mul_le_mul_of_nonneg_left (shell_cost hε z ht he) measureReal_nonneg).trans
      (hinv.radial hF z ht)).trans_eq ?_
    have he' : t^N.val = t^(N.val-1) * t := by rw [← pow_succ, Nat.sub_add_cancel N.pos]
    rw [mul_pow, he']
    ring
  have hem : {s | ε ≤ ‖F s‖ ∧ ‖F s - z‖ ≤ t} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s hs => he ?_
    have hk := (norm_sub_norm_le (F s) z).trans hs.2
    exact hs.1.trans (by linarith only [hk])
  rw [hem, measureReal_empty]
  positivity

theorem cap (N : ℕ+) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ],
      (∀ g : GroupO N, MeasurePreserving (turn L g) μ μ) →
      ∀ (z : SpinSpace N) (t : ℝ), 0 < t →
        μ.real {s | ε ≤ ‖layerMean s‖ ∧ ‖layerMean s - z‖ ≤ t} ≤ A * t^(N.val - 1) := by
  refine ⟨2^N.val / ε^(N.val - 1), by positivity, ?_⟩
  intro L μ _ hμ z t ht
  have h : Invariant μ layerMean := fun g => ⟨turn L g, hμ g, mean_turn g⟩
  exact h.cap continuous_mean.measurable hε z ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end
