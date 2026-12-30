module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A witness specifies first marks and a set of
eligible second marks. Their charges multiply because each step
can increase only one of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

open Real (exp)

/-- A first leaf specifies one task. A second leaf contributes
its whole list of eligible tasks and a required number of marks. -/
structure Witness (T : Type) where
  low : Finset T
  high : Finset T
  groups : ℕ

namespace Witness

variable (w : Witness T) (K : ℕ)

def tips : ℕ := w.low.card + w.groups

def offset (θ : ℝ) := 2*(w.tips:ℝ) - ((K*w.groups:ℕ):ℝ)*(θ/16)

def charge (θ : ℝ) (s : State T) :=
  single w.low θ s * bulk w.high θ (w.offset K θ) s

def Found (s : State T) : Prop :=
  (∀ i ∈ w.low, s i = .first) ∧
    K*w.groups ≤ (w.high.filter fun i => exposed (s i)).card

theorem control (hθ : 0 ≤ θ) : Control θ (w.charge K θ) := by
  have hu := single_control hθ w.low
  have hv := bulk_control hθ w.high (w.offset K θ)
  refine ⟨fun s => mul_nonneg (hu.nonneg s) (hv.nonneg s),?_,?_,?_,?_⟩
  · intro s i hi
    unfold charge
    rw [bulk_plain hi (.inr rfl),bulk_plain hi (.inl rfl)]
    exact mul_le_mul_of_nonneg_right (hu.first s i hi) (hv.nonneg s)
  · intro s i hi
    unfold charge
    rw [bulk_plain hi (.inr rfl),bulk_plain hi (.inl rfl)]
    linarith only [mul_le_mul_of_nonneg_right (hu.single s i hi) (hv.nonneg s)]
  · intro s i hi
    unfold charge
    rw [single_same]
    exact mul_le_mul_of_nonneg_left (hv.second s i hi) (hu.nonneg _)
  intro s i hi
  unfold charge
  rw [single_same]
  have ha := mul_le_mul_of_nonneg_left (hv.bulk s i hi) (hu.nonneg (update s i .second))
  have hb := mul_le_mul_of_nonneg_right (single_less hθ w.low s i) (hv.nonneg s)
  linarith only [ha,hb]

theorem initial : w.charge K θ (start T) =
    (2*θ*exp 2)^w.low.card * (exp (2-(K:ℝ)*(θ/16)))^w.groups := by
  rw [charge,single_start,bulk_start,mul_pow (2*θ) (exp 2),← Real.exp_natCast_mul,← Real.exp_natCast_mul,
    mul_assoc,← Real.exp_add]
  unfold offset tips
  push_cast
  ring_nf

theorem capital {ρ : ℝ} (hθ : 0 ≤ θ) (h₁ : 2*θ*exp 2 ≤ ρ)
    (h₂ : exp (2-(K:ℝ)*(θ/16)) ≤ ρ) :
    w.charge K θ (start T) ≤ ρ^w.tips := by
  rw [initial,tips,pow_add]
  have hp := (Real.exp_pos _).le.trans h₂
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hθ)
    (Real.exp_pos _).le) h₁ _) (pow_le_pow_left₀ (Real.exp_pos _).le h₂ _)
    (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg hp _)

theorem exposed_count (hθ : 0 ≤ θ) (h : w.Found K s)
    (h' : w.charge K θ s < 1) :
    2*w.tips < (w.high.filter fun i => s i = .hit).card := by
  by_contra! hc
  apply h'.not_ge
  rw [charge,single_paid h.1,one_mul,bulk_total]
  apply Real.one_le_exp_iff.mpr
  have hx : (((w.high.filter fun i => s i = .hit).card):ℝ) ≤ 2*(w.tips:ℝ) := by
    exact_mod_cast hc
  have hy : ((K*w.groups:ℕ):ℝ) ≤ ((w.high.filter fun i => exposed (s i)).card:ℝ) := by
    exact_mod_cast h.2
  unfold offset
  linarith only [hx,mul_le_mul_of_nonneg_right hy hθ]

end Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
