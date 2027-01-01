module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Adjust
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same upper bound in every intermediate box and keep a single exponential factor in the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hq : ∀ S x, 0 < entries q S x)

theorem size_mono (hM : 1 ≤ M) (hz : (1+(N:ℝ))*M ≤ a) (h : n ≤ N) :
    (1+(n:ℝ))*M ≤ a :=
  (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr h))
    (zero_le_one.trans hM)).trans hz

theorem half_bound (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d) (hM : 1 ≤ M)
    (hH : ∀ i < k, Decays q (order k r) d M (G i)) (hz : (1+(N:ℝ))*M ≤ a)
    (h : n ≤ N) (ht : 0 < m) (hm : m ≤ input k r) :
    BoundedJet (table q hq (box N)) k m (cover k a) (half G h) := by
  have hs := (Nat.div_le_self n 2).trans h
  have hi : ∀ g, (table q hq (box N)).mean (g ∘ Meet.Reading.project (box_subset hs)) =
      (table q hq (box (n/2))).mean g := Word.Survey.push_project q (box_subset hs)
  exact (bounded_pull hi ht k _).mpr
    (budget hq hh hr hd hM hH (size_mono hM hz hs) ht hm)

theorem adjust_loss (hM : 0 ≤ M) (h : M ≤ B) (ht : 0 ≤ T) (k : ℕ) :
    Marginal.Correction.loss k (M*exp (-T)) ≤ Marginal.Correction.loss k B*exp (-T) := by
  have hB := hM.trans h
  have hx : M*exp (-T) ≤ B :=
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans h
  unfold Marginal.Correction.loss
  rw [mul_assoc (k:ℝ) _ (exp _),mul_assoc ((1+B)^(k+1)),mul_assoc 2 B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl hx) _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) zero_le_two)
    (by positivity) (by positivity)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
