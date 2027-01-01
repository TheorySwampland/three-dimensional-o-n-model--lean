module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Weight
import Mathlib.Tactic.Positivity

/-! Both conditional densities and all reciprocal projections are controlled at one finite moment level selected solely by the target degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

def order (k : ℕ) := max (max 2 (exponent k)) ((k+1)*((k+1)*32))

theorem two (k : ℕ) : 2 ≤ order k := (le_max_left ..).trans (le_max_left ..)

theorem high (k : ℕ) : (k+1)*32 ≤ order k :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (le_max_right ..)

def mass (k N : ℕ) (D : ℝ) :=
  Marginal.Sheet.fee k (4*N) D + Correction.cost k (sumCost k N D)

theorem mass_pos (k N : ℕ) (hD : 0 < D) : 0 < mass k N D := by
  have h := Marginal.Sheet.fee_pos k (4*N) hD
  unfold mass Correction.cost sumCost slot
  positivity

def quotient (k N : ℕ) (D : ℝ) := Correction.reciprocal k (mass k N D)

theorem quotient_pos (k N : ℕ) (hD : 0 < D) : 0 < quotient k N D := by
  have h := mass_pos k N hD
  unfold quotient Correction.reciprocal
  positivity

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem pair (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q (order k) δ D (H i)) (N n : ℕ)
    (hr : 0 < r) (hl : r ≤ (k+1)*32) :
    BoundedJet (table q hq (box (4*N))) k r (mass k N D) (Marginal.weight H (4*N)) ∧
    BoundedJet (table q hq (box (4*N))) k r (mass k N D) (Shield.density univ (term H N n)) := by
  have hj : (k+1)*r ≤ order k := (Nat.mul_le_mul_left (k+1) hl).trans (le_max_right ..)
  refine ⟨(Correction.weight_bound hq hh (4*N) hr hd hD
    (fun i hi => (h i hi).mono (max_le (two k) hj) le_rfl le_rfl)).mono ?_,?_⟩
  · exact le_add_of_nonneg_right (by unfold Correction.cost sumCost slot;positivity)
  exact (Correction.tilt hr (total_zero H N n)
    (total_bound hq hh (by positivity) hd hD
      (fun i hi => (h i hi).mono hj le_rfl le_rfl) N n)).mono
    (le_add_of_nonneg_left (Marginal.Sheet.fee_pos k (4*N) hD).le)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem density_one (H : ℕ → Layers A) (N n : ℕ) (y : Word A (4*N)) :
    constantCoeff (Shield.density univ (term H N n) y) = 1 :=
  Shield.tilt_unit (total_zero H N n y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
