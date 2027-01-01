module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The same polynomial bound controls either weight and the reciprocal of every projected weight up to a prescribed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet

open Finset PowerSeries WordJet UniqueCFT.Report Reference
open WordJet.Refine (project)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Meet.Reading (positive)
open Update (Layers)
open Correction (cost base reciprocal Reveals)
open scoped Classical

variable {A I : Type} {k m N r s : ℕ} {δ D E : ℝ}

def fee (k N : ℕ) (D : ℝ) := Correction.cost k (base N k D)

def budget (k N : ℕ) (D : ℝ) := fee k N D + reciprocal k (fee k N D)

theorem fee_pos (k N : ℕ) (hD : 0 < D) : 0 < fee k N D := by
  unfold fee Correction.cost base
  positivity

theorem fee_mono (k : ℕ) (h : s ≤ N) (hD : 0 < D) :
    fee k s D ≤ fee k N D := by
  unfold fee Correction.cost base
  gcongr

theorem within (k N : ℕ) (hD : 0 < D) : fee k N D ≤ budget k N D := by
  have hf := fee_pos k N hD
  exact le_add_of_nonneg_right (by unfold reciprocal;positivity)

theorem invert (k N : ℕ) (hD : 0 < D) :
    reciprocal k (fee k N D) ≤ budget k N D :=
  le_add_of_nonneg_left (fee_pos _ _ hD).le

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)
    {H : ℕ → Layers A}

theorem expense (hh : Homogeneous q) (hs : s ≤ N) (hr : 0 < r) (hd : 0 < δ) (hD : 0 < D)
    (hH : ∀ i < k, Decays q (max 2 ((k+1)*r)) δ D (H i)) :
    BoundedJet (table q hq (box s)) k r (fee k N D) (Marginal.weight H s) :=
  (Correction.weight_bound hq hh s hr hd hD hH).mono (fee_mono k hs hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet
end
