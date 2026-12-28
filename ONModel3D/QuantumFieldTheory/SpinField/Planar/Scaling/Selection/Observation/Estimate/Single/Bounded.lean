module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Bounded.Ratio

/-! Approximation at a prescribed outer radius for continuous insertions.
If the two walls are close, use the zero coefficient and the lower
bound on the magnetic ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian (betaChi)
open Recovery.Layer.Match (VectorTest ratio)

def ContinuousBound (ν : State) (α M : ℝ) : Prop :=
  ∀ l R : ℕ, 1 ≤ l → l ≤ R → ∀ L : ℝ, 0 ≤ L → ∀ X : Fin 2 → Observable,
    VectorTest (box l) X → (∀ i σ, |X i σ| ≤ L) →
      ∃ b, Fit ν α X l R b (M*L)

variable {ν : State} {α C K H B L : ℝ} {l R : ℕ} {X : Fin 2 → Observable}

theorem far (a : Growth ν α C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hl : 1 ≤ l) (hd : l ≤ R-1) (h : 16*K^2*C ≤ ((R-1:ℕ):ℝ)/l)
    (h₁ : FirstRate ν 0 l (R-1) K) (h₂ : SecondRate ν 0 l (R-1) H)
    (hc : ∀ i σ, |center l i σ| ≤ B * leg ν l)
    (hL : 0 ≤ L) (hx : VectorTest (box l) X) (hb : ∀ i σ, |X i σ| ≤ L) :
    ∃ b, Fit ν α X l R b
      (max (multiple C K) ((1+B*multiple C K)*penalty C H*(2*C)) * L) := by
  have hR : l ≤ R := hd.trans (Nat.sub_le _ _)
  have hμ := reference a.free (hl.trans hR)
  obtain ⟨ht,hs,hu,hr⟩ := rates a hl hd hμ hH h h₁ h₂
  have hf := coefficient a hK hl hd hμ hs hu hx hL (hb 0)
  let b := ratio betaChi (box (R-1)) X (center l)
  refine ⟨b,hf.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hL),fun i => ?_⟩
  have hC := a.constant_pos
  have hw : 0 ≤ (1+B*multiple C K)*L := by unfold multiple; positivity
  rw [predict_residual hl hR hx]
  refine (Mode.mean_bound hμ (Critical.Cut.box_subset hd) ht hs (hx.sub (center_local hl) b)
    (cancellation a hl hd hμ hx) i hw (residual_bound hB hc hf hb i)).trans ?_
  have hp := price_pos a.free α hl (hl.trans hR)
  have hz : 0 ≤ penalty C H := by unfold penalty; positivity
  have hm : (R:ℝ)/((R-1:ℕ):ℝ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hl.trans hd))).mpr (by exact_mod_cast
      (show R ≤ 2*(R-1) by omega))
  refine (mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left
    ((price_shift a hl (hl.trans hd) (Nat.sub_le R 1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC.le) hp.le)) hz))
    hw).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) hL) hp.le)
  ring


theorem continuous_bound (a : Growth ν α C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (h₁ : ∀ l d, 1 ≤ l → l ≤ d → FirstRate ν 0 l d K)
    (h₂ : ∀ l d, 1 ≤ l → l ≤ d → SecondRate ν 0 l d H)
    (hc : ∀ l : ℕ, 1 ≤ l → ∀ i σ, |center l i σ| ≤ B * leg ν l) :
    ∃ M : ℝ, 0 < M ∧ ContinuousBound ν α M := by
  have hC := a.constant_pos
  refine ⟨max (C*(16*K^2*C+2))
    (max (multiple C K) ((1+B*multiple C K)*penalty C H*(2*C))),
    by positivity, fun l R hl hR L hL X hx hb => ?_⟩
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  rcases le_or_gt ((R:ℝ)/l) (16*K^2*C+2) with h|h
  · refine ⟨0,(fit_zero a hl hR hL (fun i => prediction_bounded (hl.trans hR)
      (.of_continuous (hx.continuous i)) (hb i))).mono a.free hl (hl.trans hR) ?_⟩
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h hC.le).trans (le_max_left ..)) hL
  rw [lt_div_iff₀ hl'] at h
  have hd : l ≤ R-1 := by
    have hh : (l:ℝ) < R := by nlinarith [show 0 ≤ 16*K^2*C*l by positivity]
    have : l < R := by exact_mod_cast hh
    omega
  have hu : 16*K^2*C ≤ ((R-1:ℕ):ℝ)/l := by
    rw [le_div_iff₀ hl',Nat.cast_sub (hl.trans hR),Nat.cast_one]
    nlinarith [show (1:ℝ) ≤ l by exact_mod_cast hl]
  obtain ⟨b, hf⟩ := far a hK hH hB hl hd hu (h₁ _ _ hl hd) (h₂ _ _ hl hd)
    (hc l hl) hL hx hb
  exact ⟨b,hf.mono a.free hl (hl.trans hR) (mul_le_mul_of_nonneg_right
    (le_max_right ..) hL)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
