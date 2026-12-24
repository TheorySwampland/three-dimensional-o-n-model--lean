module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.State
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Covariance
import Mathlib.Tactic.Linarith

/-! The positive law moves with the couplings under lattice translations, and
it is left unchanged by resampling in a finite region. Every law with this
property is dominated by it, continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_move)

variable {Λ : Finset Site} {J : LatticeBond → ℝ} {g : Site → ℝ} {F : (Site → Bool) → ℝ}

/-- Translate the signs. -/
def moved (a : Site) (ω : Site → Bool) : Site → Bool := fun x => ω (a + x)

/-- Translate the bond strengths. -/
def movedBond (a : Site) (J : LatticeBond → ℝ) : LatticeBond → ℝ := fun e => J (a + e.1, e.2)

theorem continuous_moved (a : Site) : Continuous (moved a) :=
  continuous_pi fun _ => continuous_apply _

theorem energy_move (a : Site) (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (ω : Site → Bool) : energy (move a Λ) J g ω =
      energy Λ (movedBond a J) (fun x => g (a + x)) (moved a ω) := by
  unfold energy
  rw [← sum_move_incident a Λ fun e => J e * (sign (ω e.1) * sign (ω (target e)))]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) ?_
  · simp only [movedBond, moved, target, add_assoc]
  · rw [move, Finset.sum_map]
    rfl

theorem plus_move (a : Site) (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) : plus (move a Λ) J g (fun ω => F (moved a ω)) =
      plus Λ (movedBond a J) (fun x => g (a + x)) F := by
  let E : (↥(move a Λ) → Bool) ≃ (↥Λ → Bool) := (moveIndex a Λ).symm.arrowCongr (.refl _)
  have hm (b : ↥(move a Λ) → Bool) :
      moved a (merge (fun _ => true) b) = merge (fun _ => true) (E b) := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [moved, merge_in _ _ ((mem_move a x).mpr hx), merge_in _ _ hx]
      rfl
    · rw [moved, merge_out _ _ (mt (mem_move a x).mp hx), merge_out _ _ hx]
  rw [plus, plus, sample_eq, sample_eq]
  refine congrArg₂ (· / ·) ?_ ?_
  · refine Fintype.sum_equiv E _ _ fun b => ?_
    rw [energy_move, hm]
  · refine Fintype.sum_equiv E _ _ fun b => ?_
    rw [energy_move, hm]

theorem integral_state_move (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (a : Site) (hF : Continuous F) :
    (∫ ω, F (moved a ω) ∂(state J g).toMeasure) =
      ∫ ω, F ω ∂(state (movedBond a J) fun x => g (a + x)).toMeasure := by
  have h1 := (tendsto_plus hJ g (hF.comp (continuous_moved a))).comp (tendsto_move a)
  have h2 := tendsto_plus (J := movedBond a J) (fun e => hJ _) (fun x => g (a + x)) hF
  exact tendsto_nhds_unique (h1.congr fun Λ => plus_move a Λ J g F) h2

theorem continuous_sample (Λ : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ)
    (hF : Continuous F) : Continuous fun τ => sample Λ J g τ F := by
  have hm (b : ↥Λ → Bool) : Continuous fun τ : Site → Bool => merge τ b := by
    refine continuous_pi fun x => ?_
    by_cases hx : x ∈ Λ
    · simp only [merge_in _ _ hx]
      exact continuous_const
    · simp only [merge_out _ _ hx]
      exact continuous_apply x
  have hs : Continuous sign := continuous_of_discreteTopology
  have he (b : ↥Λ → Bool) : Continuous fun τ => Real.exp (energy Λ J g (merge τ b)) := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · exact continuous_finsetSum _ fun e _ => continuous_const.mul
        ((hs.comp ((continuous_apply _).comp (hm b))).mul
          (hs.comp ((continuous_apply _).comp (hm b))))
    · exact continuous_finsetSum _ fun x _ => continuous_const.mul
        (hs.comp ((continuous_apply _).comp (hm b)))
  simp only [sample_eq]
  exact (continuous_finsetSum _ fun b _ => (hF.comp (hm b)).mul (he b)).div
    (continuous_finsetSum _ fun b _ => he b) fun τ => (partition_pos Λ J g τ).ne'

/-- The law with positive exterior signs is a Gibbs law of the signs. -/
theorem integral_sample_state (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ) (Λ : Finset Site)
    (hF : Continuous F) :
    (∫ ω, sample Λ J g ω F ∂(state J g).toMeasure) = ∫ ω, F ω ∂(state J g).toMeasure := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_plus hJ g (continuous_sample Λ J g hF)) (tendsto_plus hJ g hF) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω h
  exact sample_consistent h J g _ F

/-- It dominates every other Gibbs law of the signs. -/
theorem integral_le_state (hJ : ∀ e, 0 ≤ J e) (g : Site → ℝ)
    {μ : ProbabilityMeasure (Site → Bool)}
    (hμ : ∀ (Λ : Finset Site) (F : (Site → Bool) → ℝ), Continuous F →
      (∫ ω, sample Λ J g ω F ∂μ.toMeasure) = ∫ ω, F ω ∂μ.toMeasure)
    (hF : Continuous F) (hm : Monotone F) :
    (∫ ω, F ω ∂μ.toMeasure) ≤ ∫ ω, F ω ∂(state J g).toMeasure := by
  refine ge_of_tendsto' (tendsto_plus hJ g hF) fun Λ => ?_
  rw [← hμ Λ F hF]
  refine (integral_mono (integral_test μ (continuous_sample Λ J g hF)) (integrable_const _)
    fun ω => sample_mono hJ Λ g (fun x => Bool.le_true _) hm).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
