module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Gap
import Mathlib.Tactic.Positivity

/-! Sum the posterior coefficient comparisons through one prescribed
order and include the Taylor error of the actual prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

open Meet.Taylor (logCost ratioCost)
open Meet.Reading (positive)
open Recovery.Layer.Band.Tree (le_combine)
variable {u l t r : ℕ} {e y : ℝ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open UniqueCFT.Report
open Meet.Reading.Orbit.Insertion (Degree)
variable {X Z : Type} [Fintype X] {u₀ : X → Z} {j₀ : ℕ}

variable {v : Law (Word X N)} {z : X → Z}
    {E W B : Word X N → ℝ} {F : Finset (Fin (t+1)) → Word X N → ℝ}

structure JetBudget (P : Precision) (t : ℕ) : Prop where
  degree : ∀ j ≤ t, Fibre.Budget P j
  length : ((t+1:ℕ):ℝ) ≤ P.H

theorem order_mono (k : ℕ) (h : i ≤ j) : Fibre.order i k ≤ Fibre.order j k := by
  rw [fibre_order,fibre_order]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))

theorem order_self (t k : ℕ) : k ≤ Fibre.order t k := by
  rw [fibre_order]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^t)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem JetClose.approximate {p q : Law X} (h : JetClose P t j p q)
    (hk : 0 < k) (hj : k ≤ j) (u₀ : X → Z) {f : X → ℝ} (hf : ∀ x, |f x| ≤ P.H^6) :
    Moment q k (P.err 8) (fun x =>
      Balance.expect p u₀ f x - posteriorJet q u₀ (t+1) (logChange p q) f x) := by
  have he := h.posterior u₀ hf (P.pow_pos 6)
  rw [P.err_mul] at he
  exact (he.lower (mul_pos (P.pow_pos _) P.positive) hk hj).mono (P.err_increase (by norm_num) 7)

theorem JetClose.expand {w : Law (Word X N)} (h : JetClose P t j w v)
    (hk : 0 < k) (hj : Fibre.order (t+1) k ≤ j)
    (hu : JetBudget P (t+1)) (hw : ∀ x, |W x| ≤ P.H^6)
    (h₀ : ∀ i ≤ t+1, Moment v k (P.err (Fibre.exponent i+24))
      (fun x => Fibre.response v (terminal z) i (logChange w v) W x -
        Fibre.response v (terminal z) i E W x)) :
    Moment v k (P.err (Fibre.exponent (t+1)+26))
      (fun x => Balance.expect w (terminal z) W x - posteriorJet v (terminal z) (t+1) E W x) := by
  have h₁ := h.approximate hk ((order_self _ _).trans hj) (terminal z) hw
  have h₂ := Moment.total (range (t+1+1)) hk (by rw [card_range]; exact hu.length)
    (i := Fibre.exponent (t+1)+24) fun i hi =>
    (h₀ i (Nat.lt_succ_iff.mp (mem_range.mp hi))).relax (by
      have := mem_range.mp hi
      simp only [fibre_exponent]
      omega)
  simp only [sum_sub_distrib] at h₂
  exact (h₁.chain h₂ hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
