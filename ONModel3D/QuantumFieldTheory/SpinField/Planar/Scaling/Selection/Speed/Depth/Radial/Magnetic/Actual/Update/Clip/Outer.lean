module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Gap
import Mathlib.Tactic.Positivity

/-! One simultaneous budget for all the retained response orders.
Both the moment order and the radius exponent are fixed independently
of the spatial decay and the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row Cost lift normAt_bound mass mass_nonneg)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Actual.Update.Dual (Priced reading)
open Actual.Update.Ring (Step Physical input span)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def order (n k : ℕ) := max k ((range (n+1)).sup (fun i => input i k))
def reach (n : ℕ) := (range (n+1)).sup span

variable {ν : ProbabilityMeasure Ω} {η δ B : ℝ}

theorem outer (h : Physical ν η) (m n k a : ℕ) (hk : 0 < k) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {s : ℕ} {F G : Row A s} {H : Layers A},
      Step ν hc q z η → Decays q (order n k) δ 1 H →
      Priced q k a B F → Priced z k a B G → F 1 = G 1 →
      Cost q (order n k) (a+3*n) C (gap hc hq n H F G) ∧
      ∀ M ≥ R, ∀ (hs : M ≤ s) (r : ℕ), reach n*r ≤ M → ∀ (hr : r ≤ M) (f : Test A r),
        (∀ x, |f x| ≤ 1) →
        |gap hc hq n H F G (lift (hr.trans hs) f)| ≤
          |F (lift (hr.trans hs) f) -
            G (lift hs (∑ i ∈ range (n+1), posterior hc hq M i H (lift hr f)))| +
          C*exp (-(c*M)) := by
  choose c hc C hC R ht using fun i => Dual.result h m i k a hk hδ zero_lt_one
  let S := range (n+1)
  have hS : S.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j,_,hj⟩ := exists_min_image S c hS
  let U (i : ℕ) := B*(2^a*mass a (c i))
  have hU (i) : 0 ≤ U i := mul_nonneg hB.le (mul_nonneg (by positivity) (mass_nonneg _ _))
  have hv := sum_nonneg (s := S) (fun i _ => hU i)
  have hw := sum_nonneg (s := S) (fun i _ => mul_nonneg hB.le (hC i).le)
  refine ⟨c j,hc j,B + (∑ i ∈ S, B*C i) + ∑ i ∈ S, U i,by positivity,S.sup R,?_⟩
  intro A _ _ _ _ q z K hi hq hz s F G H hs hf hF hG he
  have ho (i) (h : i ∈ S) : input i k ≤ order n k :=
    (le_sup (f := fun i => input i k) h).trans (le_max_right _ _)
  have hh (i) (h : i ∈ S) := ht i hi hq hz hs (hf.mono (ho i h) le_rfl le_rfl) hG hB.le
  constructor
  · have hg (i) (h : i ∈ S) : Priced q (order n k) (a+3*n) (B*C i) (reading hi hq i H G) := by
      have := Nat.le_of_lt_succ (mem_range.mp h)
      exact raise (hh i h).1 (mul_nonneg hB.le (hC i).le) (ho i h) (by omega) le_rfl
    have ha := raise hF hB.le (le_max_left k (S.sup (fun i => input i k)))
      (Nat.le_add_right a (3*n)) le_rfl
    exact (gap_cost ha he hg).mono (add_nonneg hB.le hw) le_rfl le_rfl (le_add_of_nonneg_right hv)
  intro M hM hMs r hr hr' f hfx
  refine le_trans (gap_truncate hMs hr' f (C := U) (E := exp (-(c j*M))) ?_) ?_
  · intro i h
    have h₁ : R i ≤ M := (le_sup h).trans hM
    have h₂ : span i*r ≤ M := (Nat.mul_le_mul_right r (le_sup h)).trans hr
    refine ((hh i h).2 M h₁ hMs r h₂ hr' f).trans ?_
    refine (mul_le_of_le_one_right (mul_nonneg hB.le (mul_nonneg
      (mul_nonneg (by positivity) (mass_nonneg _ _)) (Real.exp_pos _).le))
        (normAt_bound q _ zero_le_one hfx)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (hj i h) (Nat.cast_nonneg _)))) (hU i)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg hB.le hw)) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
