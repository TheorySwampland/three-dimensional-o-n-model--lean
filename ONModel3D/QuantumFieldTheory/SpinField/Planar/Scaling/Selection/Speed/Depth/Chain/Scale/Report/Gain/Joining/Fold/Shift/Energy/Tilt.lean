module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Cancellation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Price the central tilt, the exterior factor and each inverse projection. -/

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

open Marginal.Correction (cost reciprocal project_inverse)
open WordJet.Refine (project)

def ceiling (k M : ℕ) (D : ℝ) := Marginal.Correction.cost k (base k M D)
def premium (k M : ℕ) (D : ℝ) := reciprocal k (ceiling k M D)
def outside (k M : ℕ) (D : ℝ) := Marginal.Correction.cost k (base k M D + base k M D)
def reserve (r : ℕ) := 4*(r+32)

theorem ceiling_pos (k M : ℕ) (hD : 0 < D) : 0 < ceiling k M D := by
  have := base_pos k M hD
  unfold ceiling Marginal.Correction.cost
  positivity

theorem premium_pos (k M : ℕ) (hD : 0 < D) : 0 < premium k M D := by
  have := ceiling_pos k M hD
  unfold premium reciprocal
  positivity

theorem ceiling_one (k M : ℕ) (hD : 0 < D) : 1 ≤ ceiling k M D := by
  have hp := base_pos k M hD
  unfold ceiling Marginal.Correction.cost
  exact one_le_mul_of_one_le_of_one_le (by simp : (1:ℝ) ≤ k+1)
    (one_le_pow₀ (n := k+1) (by linarith : 1 ≤ 1+base k M D))

variable {p : ℕ}

theorem capacity (k r : ℕ) {p : ℕ} (hp : p ≤ reserve r) :
    (k+1)*p ≤ order k r :=
  Nat.mul_le_mul_left _ (hp.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))

theorem Budget.weight (h : Budget q H k r d D)
    (hp : 0 < p) (hu : p ≤ (k+1)*reserve r) (hm : n ≤ M) :
    BoundedJet (table q hq (box n)) k p (ceiling k M D) (Marginal.weight H n) :=
  Marginal.Correction.tilt hp (Marginal.energy_zero H n)
    (h.full hq (Nat.mul_pos (Nat.succ_pos _) hp) (Nat.mul_le_mul_left _ hu) hm)

theorem Budget.inverse {I : Type} (h : Budget q H k r d D)
    (hp : 0 < p) (hu : p ≤ reserve r) (hm : n ≤ M) (a : Word A n → I) :
    BoundedJet (table q hq (box n)) k p (premium k M D)
      (fun x => (project univ (entries q (box n)) a (Marginal.weight H n) x)⁻¹) :=
  project_inverse a hp (Marginal.weight_one H n)
    (h.weight hq (Nat.mul_pos (Nat.succ_pos _) hp) (Nat.mul_le_mul_left _ hu) hm)

theorem Budget.near (h : Budget q H k r d D)
    (hp : 0 < p) (hu : p ≤ reserve r) (hm : 4*N ≤ M) :
    BoundedJet (table q hq (box (4*N))) k p (ceiling k M D) (Energy.near H N) :=
  Marginal.Correction.tilt hp (fun x => zero H _ _ x)
    (h.core hq (Nat.mul_pos (Nat.succ_pos _) hp) (capacity k r hu) hm)

theorem Budget.rest (h : Budget q H k r d D)
    (hp : 0 < p) (hu : p ≤ reserve r) (hm : 4*N ≤ M)
    (he : τ v (box (4*N)) ⊆ box M) :
    BoundedJet (table q hq (box M)) k p (outside k M D) (Energy.rest H he) := by
  have hp' := Nat.mul_pos (Nat.succ_pos k) hp
  have hx := capacity k r hu
  refine Marginal.Correction.tilt hp ?_
    ((h.short hq hp' hx hm).minus (lifted (table_crop hq h.homogeneous he).mean
      (h.core hq hp' hx hm)) hp')
  intro x
  simp only [Energy.short,Energy.core,map_sub,zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
