module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Residual
import Mathlib.Tactic.Positivity

/-! Lift the centered small test by cancelling only an explicitly exterior factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


open Energy (Budget near ceiling premium reserve)
open Word.Survey (Sheet innerSheet)
local notation "P₀" => table

variable {hq : ∀ S y, 0 < entries q S y}
    {f : Word A (2*N) → ℝ} {h : τ v (box (4*N)) ⊆ box M}

def test (f : Word A (2*N) → ℝ) (y : Sheet N A) : Direction :=
  C (f (innerSheet N y))

def packet (q : Letters A) (hq : ∀ S y, 0 < entries q S y) (H : ℕ → Layers A)
    (f : Word A (2*N) → ℝ) :=
  centeredTest (table q hq (box (4*N))) (Lattice.curtain N) (Marginal.weight H (4*N)) (test f)

def tariff (k M : ℕ) (D : ℝ) := ceiling k M D * 1 * premium k M D

theorem tariff_nonneg (k M : ℕ) (hD : 0 < D) : 0 ≤ tariff k M D :=
  mul_nonneg (mul_nonneg (Energy.ceiling_pos k M hD).le zero_le_one) (Energy.premium_pos k M hD).le

variable (hq) {t : ℕ}

theorem conditional_price (h : Budget q H k r d D)
    (ht : 0 < t) (ht' : t ≤ r+32) (hm : 4*N ≤ M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box (4*N))) k t (tariff k M D)
      (conditional (entries q (box (4*N))) (Lattice.curtain N)
        (Marginal.weight H (4*N)) (test f)) := by
  have hw : 2*(2*t) ≤ (k+1)*reserve r :=
    (show 2*(2*t) ≤ reserve r by unfold reserve; omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  refine conditional_gross _ (h.weight hq (by omega) hw hm)
    (h.inverse hq (by omega) (by unfold reserve; omega) hm _) ?_
  exact unit_bound _ _ _ (u := f ∘ innerSheet N) fun _ => hf _

theorem packet_price (h : Budget q H k r d D)
    (ht : 0 < t) (ht' : t ≤ r+32) (hm : 4*N ≤ M) (hf : ∀ y, |f y| ≤ 1) :
    BoundedJet (table q hq (box (4*N))) k t (1+tariff k M D) (packet q hq H f) :=
  (unit_bound _ _ _ (u := f ∘ innerSheet N) fun _ => hf _).minus
    (conditional_price hq h ht ht' hm hf) ht

theorem packet_eq (hh : Homogeneous q) (h : τ v (box (4*N)) ⊆ box M)
    (H : ℕ → Layers A) (f : Word A (2*N) → ℝ) :
    packet q hq H f ∘ crop h =
      centeredTest (table q hq (box M)) (Lattice.curtain N ∘ crop h)
        (near H N ∘ crop h) (test f ∘ crop h) := by
  rw [packet,Energy.exact_small]
  exact lift_center (table_crop hq hh h).mean (Energy.remainder_same H)
    (Energy.near_one H N) (Energy.remainder_one H N)

include hq in
theorem mean_eq (hh : Homogeneous q) (h : τ v (box (4*N)) ⊆ box M)
    (H : ℕ → Layers A) (f : Word A (2*N) → ℝ) :
    conditional (entries q (box M)) (Lattice.curtain N ∘ crop h)
      (near H N ∘ crop h) (test f ∘ crop h) =
    conditional (entries q (box (4*N))) (Lattice.curtain N) (Marginal.weight H (4*N))
      (test f) ∘ crop h := by
  funext y
  have he := congrFun (packet_eq hq hh h H f) y
  exact sub_right_inj.mp he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
