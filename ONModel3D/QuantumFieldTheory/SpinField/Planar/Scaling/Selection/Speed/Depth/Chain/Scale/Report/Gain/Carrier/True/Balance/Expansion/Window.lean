module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
import Mathlib.Tactic.Positivity

/-! A high likelihood moment on the growing window pays for both jets,
all exceptional atoms and every smaller input window. -/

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

/-- A finite comparison up to degree t+1, measured at moment k. -/
structure JetWindow (P : Precision) (κ y : ℝ) (a t m N : ℕ) : Prop where
  positive : 0 < y
  size : Within P (combine N m)
  floor : ∀ j ≤ combine N m, loss κ (box j) ≤ P.H
  level : ∀ j ≤ combine N m, (4*logLevel κ a j y)^(t+2) ≤ P.E
  log : 2*logCost t ≤ P.H
  ratio : 2*ratioCost (t+1) ≤ P.H

theorem Close.high_parcel {X : Type} [Fintype X] {u v : Law X} {A B : ℝ}
    (h : Close u v ((t+2)*k) B A) (hk : 0 < k) (ha : 0 < A)
    (hA : (4*A)^(t+2) ≤ P.E) : Parcel P u v k 0 := by
  refine ⟨t+2,2*A,h.right.lower ha (by positivity) (by omega),?_⟩
  rw [P.err_zero,← mul_assoc]
  norm_num
  exact hA

theorem JetWindow.fine (h : JetWindow P κ y a t m N) (hκ : 0 < κ)
    (hl : Lower p κ) (hl' : Lower q κ) (hk : 0 < k)
    (hdis : distance (2*((t+2)*k)) a p q ≤ y) (hj : j ≤ combine N m) :
    Parcel P (table p (Meet.Reading.positive hl hκ) (box j))
      (table q (Meet.Reading.positive hl' hκ) (box j)) k 0 :=
  (distance_close hκ hl hl' (by positivity) hdis j).high_parcel hk
    (level_pos _ _ _ h.positive) (h.level _ hj)

theorem JetWindow.block (h : JetWindow P κ y a t m N) (hκ : 0 < κ)
    (hl : Lower p κ) (hl' : Lower q κ) (hk : 0 < k)
    (hdis : distance (2*((t+2)*k)) a p q ≤ y) :
    let U := blockTable p (Meet.Reading.positive hl hκ) m N
    let V := blockTable q (Meet.Reading.positive hl' hκ) m N
    Parcel P U V k 0 ∧ (∀ x, |logChange U V x| ≤ P.H) ∧ JetClose P t k U V := by
  have h₀ := block_close hκ hl hl' (by positivity) hdis m N
  have ha := level_pos κ a (combine N m) h.positive
  exact ⟨h₀.high_parcel hk ha (h.level _ le_rfl),fun x =>
    (h₀.uniform x).trans (h.floor _ le_rfl),h₀.jet hk h.log h.ratio ha
      ((pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) ha.le) _).trans (h.level _ le_rfl))⟩

theorem JetWindow.history {U : Type} [Fintype U] (h : JetWindow P κ y a t m N) (hκ : 0 < κ)
    (hl : Lower p κ) (hl' : Lower q κ) (hk : 0 < k)
    (hdis : distance (2*((t+2)*k)) a p q ≤ y) (J : Word A m → Law U) :
    JetClose P t k (tape (blockTable p (Meet.Reading.positive hl hκ) m N) J)
      (tape (blockTable q (Meet.Reading.positive hl' hκ) m N) J) := by
  have h₀ := (block_close hκ hl hl' (by positivity) hdis m N).tape J
  have ha := level_pos κ a (combine N m) h.positive
  exact h₀.jet hk h.log h.ratio ha
    ((pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) ha.le) _).trans (h.level _ le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
