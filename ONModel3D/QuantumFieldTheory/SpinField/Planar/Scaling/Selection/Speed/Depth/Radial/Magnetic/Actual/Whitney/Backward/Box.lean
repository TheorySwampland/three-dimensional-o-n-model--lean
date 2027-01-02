module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Total
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Read the reverse residual before estimating it. The difference from a smaller panel is controlled in both directions. -/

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

def prediction (hc : Meet.Mixing.Interior K) (hq : ∀ L x, 0 < entries q L x)
    (H : Layers A) (d : ℕ) (h : n ≤ s) (f : Test A n) :=
  ∑ i ∈ range (d+1), posterior hc hq s i H (Reverse.lift h f)

def localGap (hc : Meet.Mixing.Interior K) (hq : ∀ L x, 0 < entries q L x)
    (H : Layers A) (d : ℕ) (F G : Reverse.Row A S) (hs : s ≤ S) (h : n ≤ s) (f : Test A n) :=
  F (Reverse.lift (h.trans hs) f) - G (Reverse.lift hs (prediction hc hq H d h f))

def Close (hc : Meet.Mixing.Interior K) (hq : ∀ L x, 0 < entries q L x)
    (H : Layers A) (d s : ℕ) (F G : Reverse.Row A S) (D : ℝ) : Prop :=
  ∀ hs : s ≤ S, ∀ n, Update.Clip.reach d*n ≤ s → ∀ (h : n ≤ s) (f : Test A n),
    (∀ x, |f x| ≤ 1) →
    |gap hc hq d H F G (Reverse.lift (h.trans hs) f) - localGap hc hq H d F G hs h f| ≤ D

omit [Nonempty A] in
theorem truncate {B : ℕ → ℝ} (hs : s ≤ S) (h : n ≤ s) (f : Test A n)
    (hh : ∀ i ∈ range (d+1), |reading hc hq i H G (Reverse.lift (h.trans hs) f) -
      G (Reverse.lift hs (posterior hc hq s i H (Reverse.lift h f)))| ≤ B i) :
    |gap hc hq d H F G (Reverse.lift (h.trans hs) f) - localGap hc hq H d F G hs h f| ≤
      ∑ i ∈ range (d+1), B i := by
  rw [gap,LinearMap.sub_apply,LinearMap.sum_apply,localGap,prediction,map_sum,map_sum,
    sub_sub_sub_cancel_left,abs_sub_comm,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hh)

theorem close (h : Physical ν η) (m d k a : ℕ) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ R : ℕ,
    ∀ {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ L x, 0 < entries q L x) (_hz : ∀ L x, 0 < entries z L x)
      {S : ℕ} {F G : Reverse.Row A S} {H : Layers A},
      Step ν hc q z η → Decays q (order d k) δ 1 H → Update.Dual.Priced z k a 2 G →
      ∀ s ≥ R, Close hc hq H d s F G (C*exp (-(c*s))) := by
  choose c hc C hC R ht using fun i => Update.Dual.result h m i k a hk hδ zero_lt_one
  let U := range (d+1)
  have hU : U.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j,_,hj⟩ := exists_min_image U c hU
  let D (i : ℕ) := 2*(2^a*mass a (c i))
  have hD (i : ℕ) : 0 ≤ D i := mul_nonneg zero_le_two
    (mul_nonneg (by positivity) (mass_nonneg _ _))
  refine ⟨c j,hc j,∑ i ∈ U, D i,sum_nonneg (fun i _ => hD i),U.sup R,?_⟩
  intro q z K hi hq hz S F G H he hH hG s hs hS n hn h₀ f hf
  rw [sum_mul]
  refine truncate hS h₀ f ?_
  intro i hv
  have ho : input i k ≤ order d k :=
    (le_sup (f := fun i => input i k) hv).trans (le_max_right ..)
  have h₁ : R i ≤ s := (le_sup hv).trans hs
  have h₂ : Update.Ring.span i*n ≤ s := (Nat.mul_le_mul_right n (le_sup hv)).trans hn
  have ha := ht i hi hq hz he (hH.mono ho le_rfl le_rfl) hG zero_le_two
  refine (ha.2 s h₁ hS n h₂ h₀ f).trans ?_
  refine (mul_le_of_le_one_right (mul_nonneg zero_le_two (mul_nonneg
    (mul_nonneg (by positivity) (mass_nonneg _ _)) (Real.exp_pos _).le))
      (normAt_bound q _ zero_le_one hf)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (hj i hv) (Nat.cast_nonneg _)))) (hD i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end
