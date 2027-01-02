module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite product consumes only finitely many fixed moment orders. An extra exterior test always needs order 144. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Finset PowerSeries TreeJet WordJet
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Condition (forecast)
open scoped Classical

variable {Ω I Y : Type} [Fintype Ω] [Fintype I] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {k n : ℕ} {B : ℝ} {F : Ω → Direction}

variable {ι : Type} {O : Ω → Direction}

theorem multiply (F : ι → Ω → Direction) (E : Finset ι) (hn : 1 ≤ n)
    (h : ∀ i ∈ E, ∀ r, 1 ≤ r → r ≤ 2^E.card*n → BoundedJet (baseline Q) k r B (F i)) :
    BoundedJet (baseline Q) k n (B^E.card) (∏ i ∈ E, F i) := by
  classical
  induction E using Finset.induction_on generalizing n with
  | empty =>
    rw [card_empty,pow_zero,prod_empty]
    exact Moment.uniform _ _ zero_le_one fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le
      (test_one ..).le
  | @insert i E hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    have he : 2^E.card*(2*n) = 2^(insert i E).card*n := by
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    have hp : 1 ≤ 2^E.card := one_le_pow₀ (by decide)
    refine (h i (mem_insert_self ..) _ (by omega : 1 ≤ 2*n)
      ((Nat.le_mul_of_pos_left _ hp).trans_eq he)).product (r := n)
      (ih (by omega) ?_)
    intro b hb r hr hr'
    exact h b (mem_insert_of_mem hb) _ hr (hr'.trans_eq he)

theorem strong (hB : 1 ≤ B) {P : ℕ} {Z : ℝ} (hZ : B^(4*P+1) ≤ Z)
    (F : ι → Ω → Direction) (E : Finset ι) (hc : E.card ≤ P)
    (h : ∀ i ∈ E, ∀ r, 1 ≤ r → r ≤ 2^P*144 → BoundedJet (baseline Q) k r (B^4) (F i))
    (ho : BoundedJet (baseline Q) k 144 B O) :
    Condition.Strong Q k Z (O * ∏ i ∈ E, F i) := by
  have hf := multiply F E (by decide : 1 ≤ 144) (fun i hi r hr hu =>
    h i hi r hr (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))))
  refine (ho.product (r := 72) hf).mono (le_trans ?_ hZ)
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ hB (by omega)

theorem local_product {A : Type} {S : Finset Site} {D : Set Site}
    {F : ι → (↥S → A) → Direction} {E : Finset ι}
    (h : ∀ i ∈ E, Local D (F i)) :
    Local D (∏ i ∈ E, F i) := by
  intro x y he
  rw [Finset.prod_apply,Finset.prod_apply]
  exact prod_congr rfl fun i hi => h i hi x y he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
