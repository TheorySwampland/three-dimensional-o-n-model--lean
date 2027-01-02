module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Calibrate
import Mathlib.Tactic.Linarith

/-! Take both deductions from the same terminal comparison. Earlier orders are priced on that very system, with the identical clipped input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}

open Relay (System)
variable {Ω C₀ Y : Type} [Fintype Ω] [Fintype C₀] [Fintype Y]
    {S : C₀ → System Ω κ} {B R : ℝ} {X : C₀ → Ω → WordJet.Direction}
    {v : ℕ → κ → ℕ → ℝ} {v' : ℕ → κ → ℕ → ℝ} {t : Fin (n+1) → ℕ}

def Ledger (S : C₀ → System Ω κ) (B R : ℝ) (X : C₀ → Ω → WordJet.Direction)
    (v v' : ℕ → κ → ℕ → ℝ) (t : Fin (n+1) → ℕ) (j k : ℕ) (a : ℝ) : Prop :=
  ∀ q : Fin (n+1), ∀ c : κ, ∀ h ≤ k,
    ∃ ρ F₀ A T M Z η : ℝ, Debit κ j n k a ρ F₀ A T M Z η ∧
    ∀ L ≥ (0:ℝ), (∀ i < h, ‖band S B R X n i‖ ≤ L) →
      (∀ u, |band S B R X n h (q,u,c) - v (t q) c h| ≤
         budget κ h ρ F₀ A L + T + fraction κ n ρ Z η * ‖band S B R X n h‖) ∧
      |v (t q) c h - v' (t q) c h| ≤
        2 * budget κ h ρ F₀ A L + T + M + 2 * fraction κ n ρ Z η * ‖band S B R X n h‖

variable (hg : Ledger S B R X v v' t j k a) (ha : 0 < a)
    (hP : 0 ≤ P) (hv : ∀ q c h, h ≤ k → |v (t q) c h| ≤ P * level a j h)
include hg ha hP hv

theorem Ledger.paid (hh : h ≤ k) :
    ‖band S B R X n h‖ ≤ 2*(P+1)*level a j h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    let L := lower a P j h
    have hL : 0 ≤ L := lower_nonneg hP a j h
    have hl : ∀ i < h, ‖band S B R X n i‖ ≤ L :=
      fun i hi => (ih i hi (hi.le.trans hh)).trans (enough hP ha.le hi j)
    let W := band S B R X n h
    have ht : 0 ≤ P*level a j h + ((slack a + 2*slack a*(P+1))*level a j h +
        (1/20:ℝ)*‖W‖) := by
      have := level_pos a j h
      have := slack_pos ha
      positivity
    have he : ‖W‖ ≤ P*level a j h + ((slack a + 2*slack a*(P+1))*level a j h +
        (1/20:ℝ)*‖W‖) := by
      refine (pi_norm_le_iff_of_nonneg ht).mpr ?_
      rintro ⟨q,u,c⟩
      rw [Real.norm_eq_abs]
      obtain ⟨ρ,F₀,A,T,M,Z,η,hd,h₀⟩ := hg q c h hh
      have h₁ := (h₀ L hL hl).1 u
      have h₂ := hd.cost ha hP hh
      have h₃ := mul_le_mul_of_nonneg_right (hd.small.trans (slack_small a)) (norm_nonneg W)
      have h₄ := abs_sub_le (W (q,u,c)) (v (t q) c h) 0
      rw [sub_zero,sub_zero] at h₄
      exact h₄.trans ((add_le_add (h₁.trans (add_le_add
        ((le_add_of_nonneg_right hd.second).trans h₂) h₃)) (hv q c h hh)).trans_eq (add_comm ..))
    have h₀ := mul_le_mul_of_nonneg_right (slack_small a) (level_pos a j h).le
    change ‖W‖ ≤ _
    linarith only [he,h₀,mul_le_mul_of_nonneg_right h₀ hP,
      mul_nonneg hP (level_pos a j h).le,level_pos a j h]

theorem Ledger.drop (q : Fin (n+1)) (c : κ) (hh : h ≤ k) :
    |v (t q) c h - v' (t q) c h| ≤ (10*slack a + 8*slack a*P)*level a j h := by
  obtain ⟨ρ,F₀,A,T,M,Z,η,hd,h₀⟩ := hg q c h hh
  have h₁ := h₀ _ (lower_nonneg hP a j h) fun i hi =>
    (hg.paid ha hP hv (hi.le.trans hh)).trans (enough hP ha.le hi j)
  exact h₁.2.trans (hd.advance ha hP hh (norm_nonneg _) (hg.paid ha hP hv hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
