module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Expense
import Mathlib.Tactic.Ring

/-! The difference between the large density and its factorization contains one exponentially small factor. -/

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

def discrepancy (k N M : ℕ) (d D : ℝ) :=
  ceiling k M D * Marginal.Correction.loss k (base k M D * exp (-(d/4*(N:ℝ))))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem difference (H : ℕ → Layers A) (he : τ v (box (4*N)) ⊆ box M) (hm : 4*N ≤ M)
    (x : Word A M) :
    Marginal.weight H M x - Energy.near H N (crop he x) * Energy.rest H he x =
      Marginal.weight H M x * (1-Shield.tilt (-tail H N M x)) := by
  have ht : constantCoeff (-tail H N M x) = 0 := by rw [map_neg,Energy.tail,zero,neg_zero]
  rw [factor,mul_sub,mul_one,Marginal.weight,← Shield.tilt_add (Marginal.energy_zero H M x) ht,
    separate hm]
  congr 2
  ring

theorem Budget.difference (h : Budget q H k r d D) (hm : 4*N ≤ M)
    (he : τ v (box (4*N)) ⊆ box M) :
    BoundedJet (table q hq (box M)) k 8 (discrepancy k N M d D)
      (fun x => Marginal.weight H M x - Energy.near H N (crop he x) * Energy.rest H he x) := by
  have hp : 0 < (16:ℕ) := by decide
  have hb : 0 < base k M D * exp (-(d/4*(N:ℝ))) :=
    mul_pos (base_pos k M h.positive) (Real.exp_pos _)
  have ht := h.tail hq (Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (by decide : 0 < 2) hp))
    (capacity k r (by unfold reserve; omega)) N M
  have hg : BoundedJet (table q hq (box M)) k ((k+1)*(2*16))
      (base k M D * exp (-(d/4*(N:ℝ)))) (fun y => -Energy.tail H N M y) := by
    simpa only [BoundedJet,map_neg_eq_map] using ht
  have hw := h.weight hq hp ((show 16 ≤ reserve r by unfold reserve; omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) (le_refl M)
  simp only [Energy.difference H he hm]
  exact hw.product (r := 8) (Marginal.Correction.relative hp hb
    (fun x => by rw [map_neg,Energy.tail,zero,neg_zero]) hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
