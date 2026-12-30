module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two exceptional masses remain small after the likelihood threshold and symmetry factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Source

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Real (log exp sqrt)
open Trace (close_to_zero log_large)
open Shape (Physics Request Stock allowance cutoff extra)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {B J m ℓ r n R a b : ℕ} {C c d y u ε : ℝ} {p q : Letters A}
    {f g : ∀ t, Word A t → ℝ} {P : Physics} {s : Request P B y u ε} {r₀ : ℕ}

theorem cap_large (hB : 1 ≤ B) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), log 2 ≤ cutoff B d := by
  filter_upwards [close_to_zero (Real.exp_pos (-log 2))] with d hd
  have hl := Real.log_le_log hd.1 hd.2.le
  rw [Real.log_exp] at hl
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h₁ : 1 ≤ allowance B := by linarith only [Shape.allowance_large hB]
  unfold cutoff
  have he : log d * allowance B ≤ log d * 1 :=
    mul_le_mul_of_nonpos_left h₁ (by linarith only [hl,h₂])
  linarith only [hl,he]

private theorem fee (hB : 1 ≤ B) (Z : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x y D : ℝ, 0 < x → 0 < y →
      x ≤ d^(2*allowance B+1) → y ≤ d^(2*allowance B+1) → 1 ≤ D → D ≤ 4 →
      x+y ≤ d ∧ 6*(Z^2*(D*exp (cutoff B d)*(x+y))) ≤ d^allowance B := by
  obtain ⟨δ,hδ,_,h⟩ := absorb_power (48*Z^2) (allowance B) (allowance B+1) (by linarith)
  obtain ⟨γ,hγ,_,hh⟩ := absorb_power 2 1 (2*allowance B+1)
    (by linarith only [Shape.allowance_large hB])
  filter_upwards [close_to_zero hδ,close_to_zero hγ] with d hd hg x y D hx hy h₁ h₂ _ h₄
  have hs : x+y ≤ 2*d^(2*allowance B+1) := by linarith only [h₁,h₂]
  refine ⟨hs.trans ((hh d hd.1 hg.2.le).trans_eq (Real.rpow_one _)),?_⟩
  rw [Shape.cutoff_inv B hd.1]
  have hd₀ := hd.1
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg hd₀.le (-allowance B))) hs
    (add_nonneg hx.le hy.le) (by positivity)) (sq_nonneg Z)
  have he : d^(-allowance B)*d^(2*allowance B+1) = d^(allowance B+1) := by
    rw [← Real.rpow_add hd₀,show -allowance B+(2*allowance B+1) = allowance B+1 by ring]
  have hh' := h d hd₀ hd.2.le
  rw [← he] at hh'
  linarith only [hf,hh']

/-- Ready-to-use error bounds for either one-sided trial and any admissible table. -/
structure Prices (t t' : Meter) (B : ℕ) (d : ℝ) : Prop where
  first : t.start ≤ trunc d
  second : t'.start ≤ trunc d
  positive : 1 ≤ trunc d
  cap : log 2 ≤ cutoff B d
  small : ∀ R ≤ 8*Shape.radius d, ∀ D : ℝ, 1 ≤ D → D ≤ 4 →
    let E := t.cost (trunc d) R + t'.cost (trunc d) R
    E ≤ d ∧ 6*((Fintype.card Group3:ℝ)^2*(D*exp (cutoff B d)*E)) ≤ d^allowance B

theorem prices (t t' : Meter) (hB : 1 ≤ B) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Prices t t' B d := by
  filter_upwards [trunc_grows t.start,trunc_grows t'.start,trunc_grows 1,cap_large hB,
    t.small B,t'.small B,fee hB (Fintype.card Group3)] with d h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,fun R hR D hD hD' =>
    h₇ _ _ _ (t.cost_pos _ _) (t'.cost_pos _ _) (h₅ _ hR) (h₆ _ hR) hD hD'⟩

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
