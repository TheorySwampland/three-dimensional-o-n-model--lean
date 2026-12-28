module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Entropy
import Mathlib.Tactic.Linarith

/-! One trial step for arbitrary good priors on the outer data.
The inner window and the magnetic trial inherit a common square-root budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior LayerBridge.Surface
open Substitute (Prior divergence bitCost divergence_nonneg bitCost_nonneg)

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
  {β a B V E p : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {A C D F T : Finset Site} {g : SpinConfiguration 2 → Fin 2 → ℝ}
  {σ : Z → SpinConfiguration 2} {m : Z → Fin 2 → ℝ} {k : Z → Pattern 2 A → ℝ}

/-- Compare the actual inner-wall update to the two-bit channel for two
priors supported on good inputs. The old observations pay a total variation
on the wall and a squared change of each trial mean. -/
theorem compare_priors (hμ : InRegion β D μ) (hA : A ⊆ C) (hC : C ⊆ D) (hD : D ⊆ T)
    (hF : F ⊆ C) (hz : Centered μ F a)
    (hg : ∀ i, Continuous fun τ => g τ i) (hg' : ∀ τ i, |g τ i| ≤ 1)
    (hw : ∀ x i, |wire β μ D C x i| ≤ 1 / 4)
    (hu : ∀ x i, |wire β μ D A x i| ≤ B)
    (hc : 0 < coefficient β D F a) (hσ : Continuous σ)
    (hk : Continuous k.uncurry) (hk' : ∀ z x, 0 < k z x)
    (hm : ∀ i, Continuous fun z => m z i) (hm' : ∀ z i, |m z i| ≤ 1 / 4)
    (he : ∀ᵐ z ∂ρ, budget β μ T D C g (σ z) ≤ E)
    (hv : ∀ᵐ z ∂ρ, (∫ x, |k z x - channel β μ T A (σ z) x| ∂base μ A) ≤ V)
    (ht : ∀ᵐ z ∂ρ, ∀ i, (m z i - bare β T F a (σ z) i) ^ 2 ≤ V)
    (h₁ : 128 * (B / coefficient β D F a) ^ 2 ≤ 1 - p)
    (h₂ : 100 * (2 * (V + E)) + 128 * (B / coefficient β D F a) ^ 2 *
      (Real.sqrt (2 * (V + E))) ^ 2 ≤ p) (P Q : Prior ρ) :
    divergence (base μ A) (P.out k) (Q.out k) ≤
      (1 - p) * bitCost (P.mean m) (Q.mean m) + p * divergence ρ P.d Q.d := by
  let v (z : Z) := average β T g (σ z)
  let r (z : Z) := model β μ D A (v z)
  have hr : Continuous r.uncurry := joint_model β μ D A
    (fun i => (continuous_average β T hg i).comp hσ)
  have hp (τ x) : 0 ≤ model β μ D C (g τ) x :=
    (model_pos hw (hg' τ) (by norm_num) x).le
  have hb := wire_bound hμ hA hC hw
  have hx (z x) : r z x ∈ Set.Icc (1 / 2) 2 := by
    have h : |r z x - 1| ≤ 2 * (1 / 4) := model_bound hb (average_bound β T hg' (σ z)) x
    constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]
  have hL : ∀ᵐ z ∂ρ, loss (base μ A) (k z) (r z) ≤ 2 * (V + E) := by
    filter_upwards [he, hv] with z hEz hVz
    have hT := outer_loss hμ hA hC hD hg (σ z)
      (fun x => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hx z x).1) hp
    have hK : Continuous (k z) := continuous_curry z hk
    have hR : Continuous (r z) := continuous_model β μ D A (v z)
    exact (loss_change (base μ A) (continuous_channel β μ T A (σ z)) hR hK
      (fun _ => (channel_pos _ _ _ _ _ _).le) (fun x => (hk' z x).le)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hVz (hT.trans hEz)) (by norm_num))
  have hM : ∀ᵐ z ∂ρ, ∀ i,
      |m z i - coefficient β D F a * v z i| ≤ Real.sqrt (2 * (V + E)) := by
    filter_upwards [he, ht] with z hEz hVz
    intro i
    have hb' : (bare β T F a (σ z) i - coefficient β D F a * v z i) ^ 2 ≤ E :=
      (outer_mean (hμ _ hC).window hC hD hF hz hg hp (σ z) i).trans hEz
    apply Real.abs_le_sqrt
    linarith only [hb', hVz i, sq_nonneg
      (m z i - 2 * bare β T F a (σ z) i + coefficient β D F a * v z i)]
  have h := P.compare Q hk hr hm hm' hk' (ae_of_all _ hx) hL hc hu
    (g := v) (ae_of_all _ fun _ _ => rfl) hM
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right h₁
      (bitCost_nonneg (P.mean_bound hm hm') (Q.mean_bound hm hm')))
    (mul_le_mul_of_nonneg_right h₂ (divergence_nonneg P.pos Q.pos)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
