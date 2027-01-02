module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common growth rate only after the calibrated decay rate
has been fixed. The resulting bound is uniform over all rear lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Filter Network Real
open Lag.Band (span)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {k : ℕ} {ρ γ τ u σ c q : ℝ}

theorem choose_sigma (hρ : 0 < ρ) (hρ' : ρ < 1) (hγ : 0 ≤ γ) (hu : 0 < u) (P : ℕ) :
    ∃ b : ℝ → ℝ → ℝ, (∀ d C, 0 < d → 0 < C → 0 < b d C) ∧
      ∀ d C, 0 < d → 0 < C → ∃ σ > (0:ℝ), σ ≤ 1 ∧ σ ≤ d/4 ∧
        ((P:ℝ)+1)*b d C ≤ σ ∧ ∃ c q, Lag.Band.Rate ρ γ (d/4) u c q ∧ 4*(8*σ) ≤ c := by
  have ht (d : ℝ) (hd : 0 < d) := Lag.Band.rate hρ hρ' hγ (show 0 < d/4 by positivity) hu
  choose c q hc using ht
  let σ (d : ℝ) (hd : 0 < d) := min 1 (min (d/4) (c d hd/32))
  have hσ (d) (hd : 0 < d) : 0 < σ d hd := by
    have := (hc d hd).positive
    unfold σ
    positivity
  refine ⟨fun d _ => if hd : 0 < d then σ d hd / ((P:ℝ)+1) else 1,?_,?_⟩
  · intro d C hd _
    dsimp only
    rw [dite_eq_left hd]
    exact div_pos (hσ _ hd) (by positivity)
  intro d C hd _
  refine ⟨σ d hd,hσ d hd,min_le_left ..,(min_le_right ..).trans (min_le_left ..),?_,
    c d hd,q d hd,hc d hd,?_⟩
  · dsimp only
    rw [dite_eq_left hd,mul_div_cancel₀ _ (by positivity)]
  linarith only [(show σ d hd ≤ c d hd/32 from (min_le_right ..).trans (min_le_right ..))]

theorem growing (κ : Type) [Fintype κ] (hσ : 0 < σ) :
    ∀ᶠ j : ℕ in atTop,
      (exp (σ*j)*exp (4*σ*j) + exp (σ*j)*exp (4*σ*j) ≤ exp (8*σ*j)) ∧
      exp (σ*j)*Relay.Near.factor κ (exp (σ*j)+exp (σ*j)) 4 ≤ exp (8*σ*j) := by
  filter_upwards [Lag.Band.factor (show 5*σ < 8*σ by linarith) zero_lt_one 2,
    Lag.Band.factor (show 2*σ < 8*σ by linarith) zero_lt_one ((Fintype.card κ:ℝ)*30)]
    with j hj hk
  rw [one_mul] at hj hk
  have h₀ : 1 ≤ exp (σ*j) := one_le_exp_iff.mpr (mul_nonneg hσ.le (Nat.cast_nonneg _))
  constructor
  · rw [← two_mul,← exp_add,show σ*j+4*σ*j = 5*σ*j by ring]
    exact hj
  refine le_trans ?_ hk
  rw [show 2*σ*(j:ℝ) = σ*j+σ*j by ring,exp_add,Relay.Near.factor]
  have h := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (Fintype.card κ:ℝ)*exp (σ*j) by positivity)
  linarith only [h]

theorem diminishing (κ : Type) [Fintype κ] (k : ℕ)
    (hc : 0 < c) (q : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      exp (-1*j) + (1+Lag.Band.coefficient κ k q)*exp (-(c/2)*j) + exp (-1*j) ≤ exp (-δ*j) := by
  let δ := min 1 (c/2)/2
  have hδ : 0 < δ := half_pos (lt_min one_pos (half_pos hc))
  have h₁ : δ < 1 := by unfold δ; linarith only [min_le_left (1:ℝ) (c/2)]
  have h₂ : δ < c/2 := by unfold δ; linarith only [min_le_right (1:ℝ) (c/2),hc]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Lag.Band.factor (neg_lt_neg h₁) (by norm_num : (0:ℝ)<1/3) 1,
    Lag.Band.factor (neg_lt_neg h₂) (by norm_num : (0:ℝ)<1/3) (1+Lag.Band.coefficient κ k q)]
    with j hj hk
  linarith only [hj,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
