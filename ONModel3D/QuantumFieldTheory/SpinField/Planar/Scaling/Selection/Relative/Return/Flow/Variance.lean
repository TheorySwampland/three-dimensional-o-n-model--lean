module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Orthogonal

/-! The energy of a bounded test is the difference between its
original second moment and the squared norm of its forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

open Scaling.Equator.Window.Bridge (pins)

variable {F G : (I → Spin 2) → ℝ}

theorem mean_value (hf : Continuous F) (hF : ∀ σ, |F σ| ≤ 1) :
    (∫ p, A.value g S F p ∂(A.joint g S).toMeasure) =
      ∫ σ, F σ ∂(pins g Finset.univ).toMeasure := by
  have h := Scaling.Equator.Window.Bridge.Relative.replace_value A g S
    (u := fun _ => 1) (fun _ _ _ => rfl) measurable_const (M := 1)
    (fun _ => abs_one.le) (fun _ => continuous_const) hf hF
  simp only [one_mul] at h
  rw [← h,A.average_joint g Finset.univ (F := fun p => F p.1)
    (hf.measurable.comp measurable_fst) (M := 1) (fun _ => hF _)]
  simp only [integral_const,probReal_univ,one_smul]

theorem energy_eq (hf : Continuous F) (hg : Continuous G)
    (hF : ∀ σ, |F σ| ≤ 1) (hG : ∀ σ, |G σ| ≤ 1) :
    energy A g S F G = (∫ σ, F σ * G σ ∂(pins g Finset.univ).toMeasure) -
      ∫ p, A.value g S F p * A.value g S G p ∂(A.joint g S).toMeasure := by
  have hb (σ) : |F σ * G σ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hG σ)).trans (hF σ)
  unfold energy connected
  rw [integral_sub ((A.value_bounded g S (hf.fun_mul hg) hb).integrable _)
    (((A.value_bounded g S hf hF).mul (A.value_bounded g S hg hG)).integrable _),
    mean_value A g S (hf.fun_mul hg) hb]

theorem gain_eq (hf : Continuous F) (hF : ∀ σ, |F σ| ≤ 1) :
    energy A g S F F - energy B g S F F =
      B.estimate g S F 2 - A.estimate g S F 2 := by
  rw [energy_eq A g S hf hf hF hF,energy_eq B g S hf hf hF hF]
  simp only [Channel.estimate,sq]
  ring

theorem gain_le_one (hf : Continuous F) (hF : ∀ σ, |F σ| ≤ 1) :
    energy A g S F F - energy B g S F F ≤ 1 := by
  rw [gain_eq A B g S hf hF]
  have hn : 0 ≤ A.estimate g S F 2 := integral_nonneg fun p => sq_nonneg _
  refine (sub_le_self _ hn).trans ?_
  refine (le_abs_self _).trans (abs_mean (B.joint g S).toMeasure fun p => ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (B.forecast_bound g S p.1 p.2 hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
