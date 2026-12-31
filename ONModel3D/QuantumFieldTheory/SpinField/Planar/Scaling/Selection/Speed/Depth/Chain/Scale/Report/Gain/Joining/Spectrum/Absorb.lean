module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A moment decaying in depth and a spatial bound growing in depth
give a joint exponential estimate after lowering the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

section

variable {α u : ℝ}

def Separates (b d e α : ℝ) : Prop :=
  ∀ i r : ℝ, 0 ≤ i → 0 ≤ r → α*(i+r) ≤ b*i ∨ α*(i+r) ≤ d*r-e*i

theorem separates (hb : 0 < b) (hd : 0 < d) (he : 0 ≤ e) :
    ∃ α > (0:ℝ), α ≤ b ∧ α ≤ d ∧ Separates b d e α := by
  let T := (b+e)/d
  have ht : 0 ≤ T := by unfold T; positivity
  have ht' : d*T=b+e := mul_div_cancel₀ _ hd.ne'
  let α := min d (b/(1+T))
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ d := min_le_left _ _
  have hm : α*(1+T) ≤ b :=
    (le_div_iff₀ (by positivity : 0 < 1+T)).mp (min_le_right _ _)
  refine ⟨α,ha,(le_mul_of_one_le_right ha.le (le_add_of_nonneg_right ht)).trans hm,ha',?_⟩
  intro i r hi hr
  have h := mul_le_mul_of_nonneg_right hm hi
  rcases le_total r (T*i) with hs|hs
  · left
    linarith only [h,mul_le_mul_of_nonneg_left hs ha.le]
  right
  linarith only [h,congrArg (· * i) ht',mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha')]

theorem Separates.split (h : Separates b d e α) (i r : ℕ) :
    exp (-(b*i)) ≤ exp (-(α*i))*exp (-(α*r)) ∨
    exp (e*i)*exp (-(d*r)) ≤ exp (-(α*i))*exp (-(α*r)) := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  rcases h i r (Nat.cast_nonneg _) (Nat.cast_nonneg _) with ht|ht
  · left
    linarith only [ht]
  right
  linarith only [ht]

end

/-! Use the small whole-vector estimate near the center and the
crude layer bound beyond the separating radius. -/

section

variable {x : Base β K p}

variable {α : ℝ}

omit [Nonempty A] in
theorem absorb {hp : Trace.Strict p} (hk : 1 ≤ k) (ha : α ≤ b)
    (hs : Separates b d e α) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : Slim hp k d (D*exp (e*i)) V) (hm : NormLE p k (B*exp (-(b*i))) V) :
    Slim hp k α ((2*B+D)*exp (-(α*i))) V := by
  have hx : B ≤ 2*B+D := (le_mul_of_one_le_left hB one_le_two).trans (le_add_of_nonneg_right hD)
  refine ⟨NormLE.mono hm (mul_le_mul hx (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hB.trans hx)),?_⟩
  intro r
  rcases hs.split i r with h|h
  · refine (Tier.step_lp (hp := hp) hk hm r (r+1)).2.trans ?_
    rw [← two_mul,← mul_assoc 2,mul_assoc (2*B+D)]
    exact mul_le_mul (le_add_of_nonneg_right hD) h (Real.exp_pos _).le (hB.trans hx)
  refine (hv.step r).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity)) h (by positivity) (hB.trans hx)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
