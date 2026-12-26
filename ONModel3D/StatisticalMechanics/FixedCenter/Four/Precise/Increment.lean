module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Increment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Gain

/-! Cancellation of the earlier log likelihood under the tower property. The mean
entropy difference is exactly the mean relative entropy of this one update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Information
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
  {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  (D : Channel (T → Spin N) κ) {Q Q' : History T N}

theorem log_tame (h : Levels Q) (i : κ) :
    Tame fun σ => Real.log (D.mass (posterior hab hH Q σ) i / D.ref i) :=
  tame_levels (f := fun S σ => Real.log (D.mass (record hab hH S σ) i / D.ref i))
    h fun S => ((mass_continuous hab hH D S i).div_const _).log
      fun _ => (div_pos (D.mass_pos _ i) (D.ref_pos i)).ne'

theorem increment_tame (h : Levels Q) (h' : Levels Q') :
    Tame fun σ => D.increment (posterior hab hH Q σ) (posterior hab hH Q' σ) := by
  simp only [Channel.increment_eq]
  exact tame_sub (entropy_tame hab hH D h') (tame_sum _ fun i =>
    tame_mul (log_tame hab hH D h i) (mass_tame hab hH D h' i))

theorem mean_increment (hQ : Adapted a b Q) (h : Levels Q)
    (hQ' : Adapted a b Q') (h' : Levels Q') (hs : ∀ σ, Q σ ⊆ Q' σ) :
    mean H (fun σ => D.entropy (posterior hab hH Q' σ) - D.entropy (posterior hab hH Q σ)) =
      mean H (fun σ => D.increment (posterior hab hH Q σ) (posterior hab hH Q' σ)) := by
  let P := posterior hab hH Q
  let P' := posterior hab hH Q'
  let w (i : κ) (σ : Config T N) := Real.log (D.mass (P σ) i / D.ref i)
  have ht {U : History T N} (hu : Levels U) (i : κ) :=
    tame_mul (log_tame hab hH D h i) (mass_tame hab hH D hu i)
  have he (i : κ) : mean H (fun σ => w i σ * D.mass (P σ) i) =
      mean H (fun σ => w i σ * D.mass (P' σ) i) :=
    tower_posterior hab hH (D.cont i) hQ h hQ' h' hs (log_tame hab hH D h i)
      (posterior_observed hab hH hQ (fun E => Real.log (D.mass E i / D.ref i)))
  simp only [Channel.increment_eq]
  rw [mean_sub hH (entropy_tame hab hH D h') (entropy_tame hab hH D h),
    mean_sub hH (entropy_tame hab hH D h') (tame_sum _ (ht h'))]
  have heq (σ : Config T N) :
      D.entropy (P σ) = ∑ i, Real.log (D.mass (P σ) i / D.ref i) * D.mass (P σ) i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  dsimp only [P] at heq
  simp only [heq, mean_sum hH _ (ht h), mean_sum hH _ (ht h')]
  congr 1
  exact Finset.sum_congr rfl fun i _ => he i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
