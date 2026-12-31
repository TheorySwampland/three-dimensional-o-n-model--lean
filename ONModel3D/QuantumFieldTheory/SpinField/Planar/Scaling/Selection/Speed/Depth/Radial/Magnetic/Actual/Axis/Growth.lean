module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Setup

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Arbitrarily slow exponential growth survives shifts and finite
differences. Either end of the integer axis can absorb a geometric factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Real (exp)
variable {γ r C : ℝ}

theorem growth_pos (γ : ℝ) (j : ℤ) : 0 < growth γ j := Real.exp_pos _

theorem shifted (hγ : 0 ≤ γ) (j k : ℤ) :
    growth γ (j+k) ≤ growth γ j * growth γ k := by
  unfold growth
  rw [← Real.exp_add,Int.cast_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le ..) hγ)

theorem slower (hu : r < 1) :
    ∃ γ > (0:ℝ), r * exp γ < 1 := by
  have h : Continuous (fun x : ℝ => r * exp x) := by fun_prop
  have h₀ : r * exp 0 < 1 := by simpa using hu
  have hw := ((h.tendsto 0).eventually_lt_const h₀).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨γ,hγ,hγ'⟩ := (hw.and self_mem_nhdsWithin).exists
  exact ⟨γ,hγ',hγ⟩

theorem vanish (hr : 0 < r) (hu : r < 1) (j : ℤ) {a : ℝ}
    (h : ∀ γ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n : ℕ,
      a ≤ C * r^n * growth γ j * exp (γ*n)) : a ≤ 0 := by
  obtain ⟨γ,hγ,hγ'⟩ := slower hu
  obtain ⟨B,_,hb⟩ := h γ hγ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ r*exp γ by positivity) hγ').const_mul (B*growth γ j)
  rw [mul_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  rw [mul_pow,← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  exact (hb n).trans_eq (by ring)

theorem right_growth (hγ : 0 ≤ γ) (j : ℤ) (n : ℕ) :
    growth γ (j+n) ≤ growth γ j * exp (γ*n) := by
  simpa [growth] using shifted hγ j n

theorem left_growth (hγ : 0 ≤ γ) (j : ℤ) (n : ℕ) :
    growth γ (j-n) ≤ growth γ j * exp (γ*n) := by
  simpa [growth,sub_eq_add_neg] using shifted hγ j (-n)

variable {E : Type*} [AddCommGroup E]

def diff (f : ℤ → E) (j : ℤ) := f (j+1) - f j

theorem diff_sub (f g : ℤ → E) : diff (f-g) = diff f - diff g := by
  funext j
  exact sub_sub_sub_comm ..

theorem iter_sub (n : ℕ) (f g : ℤ → E) :
    diff^[n] (f-g) = diff^[n] f - diff^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,diff_sub,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem lower_diff {P : (ℤ → E) → Prop}
    (hp : ∀ f, P f → P (diff f)) (hz : ∀ f, P f → diff f = 0 → f = 0)
    {f : ℤ → E} (hf : P f) (n : ℕ) (h : diff^[n] f = 0) : f = 0 := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact hz f hf (ih (hp f hf) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
