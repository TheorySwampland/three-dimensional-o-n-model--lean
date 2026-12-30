module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Meter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential trial and potential tails on the common logarithmic truncation. -/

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

theorem exp_trunc (hc : 0 < c) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), exp (-(c*trunc d)) ≤ d^v := by
  filter_upwards [close_to_zero one_pos,close_to_zero (Real.exp_pos (-(v/c)))] with d hd ht
  have hl := Real.log_le_log ht.1 ht.2.le
  rw [Real.log_exp] at hl
  let L := (⌈1-log d⌉₊:ℝ)
  have hs : -log d ≤ L :=
    (by linarith : -log d ≤ 1-log d).trans (Nat.le_ceil _)
  have hL : v ≤ L*c := (div_le_iff₀ hc).mp
    (le_trans (by linarith only [hl] : v/c ≤ -log d) hs)
  have he := mul_le_mul hL hs (neg_nonneg.mpr (Real.log_nonpos hd.1.le hd.2.le))
    (hv.trans hL)
  rw [trunc,Nat.cast_pow,Real.rpow_def_of_pos hd.1]
  apply Real.exp_le_exp.mpr
  change -(c*L^2) ≤ _
  linarith only [he]

theorem potential_tail (hc : 0 < c) (b : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), d^(-(b:ℝ))*exp (-(c*((3*trunc d+1:ℕ):ℝ))) ≤ d := by
  filter_upwards [close_to_zero one_pos,exp_trunc hc (by positivity : 0 ≤ (b:ℝ)+1)] with d hd he
  have h₁ : (trunc d:ℝ) ≤ ((3*trunc d+1:ℕ):ℝ) :=
    Nat.cast_le.mpr (by omega)
  refine (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left h₁ hc.le))).trans he) (Real.rpow_nonneg hd.1.le _)).trans_eq ?_
  rw [← Real.rpow_add hd.1,neg_add_cancel_left,Real.rpow_one]

theorem Meter.cost_pos (t : Meter) (ℓ R : ℕ) : 0 < t.cost ℓ R := by
  have := t.pos
  unfold cost
  positivity

theorem Meter.small (t : Meter) (B : ℕ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ R ≤ 8*Shape.radius d, t.cost (trunc d) R ≤ d^(2*allowance B+1) := by
  let E := 2*allowance B+1
  have hE : 0 < E := by unfold E allowance; positivity
  have hC := t.pos
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_power (t.C*9^t.J) E (E+1) (by linarith)
  filter_upwards [close_to_zero hδ,exp_trunc t.decay (by positivity : 0 ≤ E+1+t.J)]
    with d hd he R hR
  have hd₁ := hd.2.le.trans hδ'
  have h₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd₁ (by norm_num : -(1:ℝ) ≤ 0)
  have h₁ : (Shape.radius d:ℝ) ≤ d^(-(1:ℝ)) :=
    (Nat.floor_le (Real.rpow_nonneg hd.1.le (-(1/30:ℝ)))).trans
      (Real.rpow_le_rpow_of_exponent_ge hd.1 hd₁ (by norm_num))
  have h₂ : 1+(R:ℝ) ≤ 9*d^(-(1:ℝ)) := by
    have hh : (R:ℝ) ≤ 8*(Shape.radius d:ℝ) := by exact_mod_cast hR
    linarith only [h₀,h₁,hh]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ t.J) hC.le
  refine (mul_le_mul h₃ he (Real.exp_pos _).le (by have := hd.1; positivity)).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hd.1.le,← mul_assoc, mul_assoc (t.C*9^t.J),
    ← Real.rpow_add hd.1,show -(1:ℝ)*t.J+(E+1+t.J) = E+1 by ring]
  exact h d hd.1 hd.2.le

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
