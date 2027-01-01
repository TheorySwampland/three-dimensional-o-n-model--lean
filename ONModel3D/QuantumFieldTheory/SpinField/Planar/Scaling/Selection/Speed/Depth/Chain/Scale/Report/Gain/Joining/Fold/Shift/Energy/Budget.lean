module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Cost
import Mathlib.Tactic.Ring

/-! Choose the moment order once and pay the same polynomial cost for all spatial cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy

open Finset PowerSeries WordJet
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
variable {A : Type} {i j k r n N M : ℕ} {u v : Site} {d D c B δ : ℝ}
    {H : ℕ → Layers A} {I : Finset ℕ} {V : Finset Site}

open Chain.Scale.Report.Gain.Carrier (layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S y, 0 < entries q S y)

structure Budget (q : Letters A) (H : ℕ → Layers A) (k r : ℕ) (d D : ℝ) : Prop where
  homogeneous : Homogeneous q
  rate : 0 < d
  positive : 0 < D
  layers : ∀ i < k, Decays q (order k r) d D (H i)

variable {p : ℕ}

theorem Budget.short (h : Budget q H k r d D) (hp : 0 < p) (hu : p ≤ order k r)
    (hm : 4*N ≤ M) :
    BoundedJet (table q hq (box M)) k p (base k M D) (Energy.short H N M) := by
  refine price hq h.homogeneous hp h.positive (range_mono (by omega : 4*N/16+1 ≤ M+1))
    (box_subset (by omega : 3*M/4 ≤ M)) ?_ M
  exact fun i hi t _ => ((h.layers i hi).mono hu le_rfl le_rfl).column h.rate t

theorem Budget.core (h : Budget q H k r d D) (hp : 0 < p) (hu : p ≤ order k r)
    (hm : 4*N ≤ M) :
    BoundedJet (table q hq (box (4*N))) k p (base k M D) (Energy.core H N) := by
  refine price hq h.homogeneous hp h.positive (range_mono (by omega : 4*N/16+1 ≤ M+1))
    (box_subset (by omega : N ≤ M)) ?_ (4*N)
  exact fun i hi t _ => ((h.layers i hi).mono hu le_rfl le_rfl).column h.rate t

theorem Budget.full (h : Budget q H k r d D) (hp : 0 < p) (hu : p ≤ order k r)
    (hm : n ≤ M) :
    BoundedJet (table q hq (box n)) k p (base k M D) (Marginal.energySeries H n) := by
  rw [entire]
  refine price hq h.homogeneous hp h.positive (range_mono (by omega : n/16+1 ≤ M+1))
    (box_subset (by omega : 3*n/4 ≤ M)) ?_ n
  exact fun i hi t _ => ((h.layers i hi).mono hu le_rfl le_rfl).column h.rate t

theorem Budget.tail (h : Budget q H k r d D) (hp : 0 < p) (hu : p ≤ order k r) (N M : ℕ) :
    BoundedJet (table q hq (box M)) k p (base k M D * exp (-(d/4*(N:ℝ)))) (Energy.tail H N M) := by
  have ht := mul_pos h.positive (Real.exp_pos (-(d/4*(N:ℝ))))
  rw [show base k M D * exp (-(d/4*(N:ℝ))) = base k M (D * exp (-(d/4*(N:ℝ)))) by
    unfold base; ring]
  refine price hq h.homogeneous hp ht (sdiff_subset.trans (range_mono
    (by omega : M/16+1 ≤ M+1))) (box_subset (by omega : 3*M/4 ≤ M)) ?_ M
  exact fun i hi t ht => long_layer h.rate ((h.layers i hi).mono hu le_rfl le_rfl) (mem_sdiff.mp ht).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
