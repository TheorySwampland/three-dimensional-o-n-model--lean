module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Physics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Stock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Statistic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use one logarithmic truncation and one local radius for two possibly different trial estimates. -/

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

/-- The constants in a one-sided trial may differ between the two laws. -/
structure Meter where
  start : ℕ
  scale : ℝ
  C : ℝ
  J : ℕ
  c : ℝ
  pos : 0 < C
  decay : 0 < c

def Meter.cost (t : Meter) (ℓ R : ℕ) : ℝ :=
  t.C*(1+R)^t.J*exp (-(t.c*ℓ))

def Meter.offers (t : Meter) (p : Letters A) (f : ∀ i, Word A i → ℝ) : Prop :=
  ∀ ℓ m r n R : ℕ, t.start ≤ ℓ → t.scale*(ℓ:ℝ)^4 ≤ m → r+2*m+2*ℓ ≤ n → n+m ≤ R →
    Trial p f (3*ℓ) m r n R (t.cost ℓ R)

def trunc (d : ℝ) : ℕ := ⌈1-log d⌉₊^2

def localSize (t t' : Meter) (d : ℝ) : ℕ :=
  (64+⌈t.scale⌉₊+⌈t'.scale⌉₊)*(trunc d)^4

theorem trunc_poly : Trace.Poly (fun d => (trunc d:ℝ)) := by
  have h : Trace.Poly (fun d => (⌈1-log d⌉₊:ℝ)) := by
    refine ⟨2,one_le_two,1,?_⟩
    filter_upwards [close_to_zero one_pos] with d hd
    have hl := log_large hd.1 hd.2.le
    have h₁ := Nat.ceil_lt_add_one (zero_le_one.trans hl)
    rw [pow_one]
    exact ⟨Nat.cast_nonneg _,by linarith only [hl,h₁]⟩
  simpa only [trunc,Nat.cast_pow] using h.pow 2

theorem local_poly (t t' : Meter) : Trace.Poly (fun d => (localSize t t' d:ℝ)) := by
  simp only [localSize,Nat.cast_mul,Nat.cast_pow]
  exact (Trace.Poly.const (Nat.cast_nonneg _)).mul (trunc_poly.pow 4)

theorem trunc_grows (L : ℕ) : ∀ᶠ d in 𝓝[>] (0:ℝ), L ≤ trunc d := by
  filter_upwards [close_to_zero (Real.exp_pos (-(L:ℝ)))] with d hd
  have hl := Real.log_le_log hd.1 hd.2.le
  rw [Real.log_exp] at hl
  have h₁ : (L:ℝ)+1 ≤ (⌈1-log d⌉₊:ℝ) :=
    (by linarith only [hl] : (L:ℝ)+1 ≤ 1-log d).trans (Nat.le_ceil _)
  have h₂ : L+1 ≤ ⌈1-log d⌉₊ := by exact_mod_cast h₁
  exact (Nat.le_succ L).trans (h₂.trans (le_self_pow₀ (by omega) (by decide)))

theorem local_size (t t' : Meter) (hd : 1 ≤ trunc d) :
    3*trunc d+1 ≤ localSize t t' d ∧
    t.scale*(trunc d:ℝ)^4 ≤ localSize t t' d ∧ t'.scale*(trunc d:ℝ)^4 ≤ localSize t t' d := by
  let Z := 64+⌈t.scale⌉₊+⌈t'.scale⌉₊
  have h₁ : 64*trunc d ≤ localSize t t' d :=
    Nat.mul_le_mul (by unfold Z; omega : 64 ≤ Z) (le_self_pow₀ hd (by decide))
  refine ⟨by omega,?_,?_⟩ <;> rw [localSize,Nat.cast_mul,Nat.cast_pow]
  · exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      (by positivity)
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
    (by positivity)

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
