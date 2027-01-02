module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the two complete residuals through the same intermediate bounded output. The row costs retain only fixed polynomial factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

open Filter Finset Reference UniqueCFT.Report MeasureTheory
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Meet.Taylor (table)
open Reverse (Row Test normAt normAt_bound normAt_nonneg Cost mass mass_nonneg)
open Update (Layers posterior average average_apply)
open Update.Clip (order reach gap)
open Actual.Update.Dual (reading Priced)
open Actual.Update.Ring (input Step Physical)
open Meet (PositiveScale)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d n N S s k a j r : ℕ} {K : Channel (width m) A}
    {D δ η y C B : ℝ} {ν : ProbabilityMeasure Ω}
    {p q z p' : Letters A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ L x, 0 < entries p L x} {hq : ∀ L x, 0 < entries q L x}
    {hp' : ∀ L x, 0 < entries p' L x} {hz : ∀ L x, 0 < entries z L x}
    {P H : Layers A} {F G U V : Reverse.Row A S}

def loss (a b c n N : ℕ) (C : ℝ) :=
  2 + (1+(n:ℝ))^b + (1+(n:ℝ))^c + (4*(1+(N:ℝ))^a + C*(1+(N:ℝ))^b)

omit [Nonempty A] in
theorem match_gap {b c : ℕ}
    (h : s ≤ N) (hn : N ≤ S) (hr : n ≤ s) (hsize : Update.Clip.reach d*n ≤ s)
    (hk : 0 < k) (hC : 0 < C) (hD : 0 ≤ D)
    (hu : Update.Dual.Priced p' k a 2 U) (hv : Update.Dual.Priced z k a 2 V)
    (h₁ : Near G F b D) (h₂ : Near V U b D)
    (h₃ : Close hc hp P d s F U D) (h₄ : Close hc hq H d s G V D)
    (h₅ : Cost p j c D (gap hc hp d P F U))
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1)
    (he : Common.Holds hp' hz h k C D (prediction hc hp P d hr f)
      (prediction hc hq H d hr f)) :
    |gap hc hq d H G V (Reverse.lift (hr.trans (h.trans hn)) f)| ≤ loss a b c n N C*D := by
  have hc₁ := h₃ (h.trans hn) n hsize hr f hf
  have hc₂ := h₄ (h.trans hn) n hsize hr f hf
  have ht := h₁ n (hr.trans (h.trans hn)) f hf
  have hw := output hu hv hk h hn hC he h₂
  have hg := (h₅.bound n (hr.trans (h.trans hn)) f).trans
    (mul_le_of_le_one_right (mul_nonneg hD (by positivity)) (normAt_bound p j zero_le_one hf))
  let lp := localGap hc hp P d F U (h.trans hn) hr f
  let lq := localGap hc hq H d G V (h.trans hn) hr f
  have hl : |lq-lp| ≤ D*(1+(n:ℝ))^b + (4*(1+(N:ℝ))^a + C*(1+(N:ℝ))^b)*D := by
    unfold lq lp localGap
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add ht hw)
  have hb (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  rw [abs_sub_comm] at hc₁
  exact (hb _ lq).trans ((add_le_add hc₂ ((hb lq lp).trans ((add_le_add hl
    ((hb lp _).trans (add_le_add hc₁ hg))).trans le_rfl))).trans_eq (by unfold loss; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
