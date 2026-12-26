module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Definition
import Mathlib.Tactic.FunProp

/-! Assignment of signal and noise scale to each replica. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ R : Type} {σ : ℝ}
local notation "E" => (ι → ℝ)

@[simp]
theorem scale_none (b : κ → Bool) (σ : ℝ) : scale b σ none = σ := rfl

@[simp]
theorem reading_none (b : κ → Bool) (A : Signal ι) : reading b A none = A.1 := rfl

theorem scale_initial (a : Option R) (σ : ℝ) : scale (initial R) σ a = σ := by
  cases a <;> rfl

theorem scale_inl (a : R) (σ : ℝ) :
    scale (increment R) σ (some (Sum.inl a)) = σ := rfl

theorem scale_inr (a : R) (σ : ℝ) :
    scale (increment R) σ (some (Sum.inr a)) = 2 * σ := rfl

theorem le_scale (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) : σ ≤ scale b σ a := by
  unfold scale
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right hσ.le
  · exact le_rfl

theorem scale_pos (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) : 0 < scale b σ a :=
  hσ.trans_le (le_scale b hσ a)

theorem scale_le (b : κ → Bool) (hσ : 0 < σ) (a : Option κ) : scale b σ a ≤ 2 * σ := by
  unfold scale
  split
  · exact le_rfl
  · rw [two_mul]
    exact le_add_of_nonneg_right hσ.le

theorem continuous_reading (b : κ → Bool) (a : Option κ) :
    Continuous fun A : Signal ι => reading b A a := by
  unfold reading
  split
  · exact continuous_snd
  · exact continuous_fst

theorem continuous_replica (a : Option κ) :
    Continuous fun x : Stack κ ι => Linear.replica x a :=
  continuous_pi fun _ => continuous_apply _

theorem measurable_replica (a : Option κ) :
    Measurable fun x : Stack κ ι => Linear.replica x a :=
  Measurable.of_eval fun i => measurable_pi_apply (a, i)

theorem law_withDensity [Fintype ι] [Fintype κ] (μ : Measure E) (b : κ → Bool) (σ : ℝ) :
    law μ b σ = ((stackPrior μ κ).prod volume).withDensity fun u =>
      ENNReal.ofReal (likelihood μ b σ u.1 u.2) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
