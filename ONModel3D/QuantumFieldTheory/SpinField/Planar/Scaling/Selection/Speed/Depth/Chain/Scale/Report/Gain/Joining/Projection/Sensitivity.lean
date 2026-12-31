module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Certified
import UniqueCFT.Lattice.Report.Energy
import Mathlib.Tactic.Positivity

/-! Average the per-grade error using the same residue at the two laws.
The length of the disclosure list is fixed throughout the approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)
open History (Stage origin atIndex Disclosure)
open Real (log)
open scoped Classical

variable {X : Type} {V : Finset Site} {δ ρ : ℝ}

section

open Reference
open Recovery.Letter (Word)
open Tile (θ)

variable [Fintype X] {n j : ℕ} {P Q : Law (Word X n)} {l : List (Stage X)}

def lossAt (s : Stage X) (P : Law (Word X n)) (j : ℕ) (x : Word X n) :=
  (Phase.schedule j).change (box n) 0 (fun S => log (s.prob P x S))

theorem loss_expansion (s : Stage X) (P : Law (Word X n)) (j : ℕ) (x : Word X n) :
    lossAt s P j x = (θ j (n+1)).mean fun t =>
      -log (quotient s P (origin n) (Phase.before j (box n) 0 (Phase.lift t + 0)) x) := by
  simp_rw [quotient_log]
  exact (residue_shift j (n+1) (n := n) (by omega) 0
    (fun S => log (s.prob P x S) - log (s.prob P x (insert 0 S)))).symm

theorem change_mean (hd : 0 ≤ δ) (h : Near P Q δ) (hr : 0 < ρ)
    (hp : Protected P l j ρ) (hq : Protected Q l j ρ) (a : Fin l.length) :
    P.mean (fun x => |lossAt (atIndex l a) P j x - lossAt (atIndex l a) Q j x|) ≤
      ρ⁻¹*(Fintype.card X*(2*δ)) := by
  let f (R : Law (Word X n)) (t : Tile.Residue j (n+1)) (x : Word X n) :=
    -log (quotient (atIndex l a) R (origin n) (Phase.before j (box n) 0 (Phase.lift t + 0)) x)
  simp_rw [loss_expansion]
  exact mean_error P (θ j (n+1)) (f P) (f Q) fun t =>
    log_ratio_error _ _ _ hd h hr (hp a t) (hq a t)

theorem fee_error (hd : 0 ≤ δ) (h : Near P Q δ) (hr : 0 < ρ)
    (hp : Protected P l j ρ) (hq : Protected Q l j ρ) :
    P.mean (fun x => |History.fee (Phase.schedule j) P x 0 l -
      History.fee (Phase.schedule j) Q x 0 l|) ≤
        l.length*(ρ⁻¹*(Fintype.card X*(2*δ))) := by
  let f (a : Fin l.length) (x : Word X n) :=
    |lossAt (atIndex l a) P j x - lossAt (atIndex l a) Q j x|
  refine le_trans (b := P.mean fun x => ∑ a, f a x) (P.mean_mono fun x => ?_) ?_
  · rw [grade_sum,grade_sum,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [P.mean_sum univ f]
  simpa only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun a _ => change_mean hd h hr hp hq a)

end

/-! A Lipschitz constant independent of the size of the prediction box.
One term comes from the private log probability and one from each grade. -/

section

open Reference Carrier
open Recovery.Letter (Word)
open Tile (Sample record experiment format joint θ Residue)
open Critical.Cut (box_subset)
open Recovery.Layer.Band.Tree (combine)

variable {A U B : Type} [Fintype U] [Nonempty U] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {m n j k : ℕ}
    {b : U → B} {l : List (Stage (Word A m × U))}
    {K : Word A m → Law U} {κ : ℝ}

variable [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {q : Letters B} {hq : ∀ S y, 0 < entries q S y} {H : Word A m → Law B}
    {a : Bounds} {ε : ℝ}

variable {p' : Letters A} {q' : Letters B} {H' : Word A m → Law B}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S y, 0 < entries q' S y}
    {K' : Word A m → Law U}

def Bounds.sensitivity (a : Bounds) (A U : Type) [Fintype A] [Fintype U] (m s : ℕ) :=
  a.δ⁻¹ + s*((a.floor A U m)⁻¹*(Fintype.card (Word A m × U) * 2))

theorem Bounds.sensitivity_pos (a : Bounds) (A U : Type) [Fintype A] [Nonempty A]
    [Fintype U] [Nonempty U] (m s : ℕ) : 0 < a.sensitivity A U m s := by
  have hδ := a.kernel
  have hρ := a.floor_pos A U m
  unfold sensitivity
  positivity

theorem Certified.guard (h : Certified a hp hq H K b l) (n : ℕ) :
    Protected (historyLaw hp K n) l a.j (a.floor A U m) :=
  protected_of h.fine h.disclosure a.letter h.lower a.kernel h.privateFloor a.j n

theorem law_charge (h : Certified a hp hq H K b l) (h' : Certified a hp' hq' H' K' b l)
    (he : 0 ≤ ε) (hv : Near (historyLaw hp K n) (historyLaw hp' K' n) ε)
    (hk : ∀ w, ∑ u, |(K w).mass u - (K' w).mass u| ≤ ε) :
    (historyLaw hp K n).mean (fun x =>
      |charge hp K l a.j n x - charge hp' K' l a.j n x|) ≤ a.sensitivity A U m l.length * ε := by
  let P := historyLaw hp K n
  let Q := historyLaw hp' K' n
  let f (x : Word (Word A m × U) n) := |History.fee (Phase.schedule a.j) P x 0 l -
    History.fee (Phase.schedule a.j) Q x 0 l|
  have hb (w : Word A m) (u : U) : |log ((K w).mass u) - log ((K' w).mass u)| ≤ a.δ⁻¹*ε := by
    rw [← div_eq_inv_mul]
    exact (StatisticalMechanics.PhaseDiagram.Quenched.abs_log_sub_log_le a.kernel
      (h.privateFloor w u) (h'.privateFloor w u)).trans
      (div_le_div_of_nonneg_right ((single_le_sum
        (f := fun u => |(K w).mass u - (K' w).mass u|) (fun _ _ => abs_nonneg _) (mem_univ u)).trans
          (hk w)) a.kernel.le)
  refine le_trans (b := P.mean fun x => a.δ⁻¹*ε + f x) (P.mean_mono fun x => ?_) ?_
  · rw [charge,charge,History.score,History.score,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hb _ _) le_rfl)
  rw [Law.mean_add,Law.mean_const,Bounds.sensitivity,add_mul,mul_assoc,mul_assoc,mul_assoc]
  exact add_le_add le_rfl (fee_error he hv (a.floor_pos A U m) (h.guard n) (h'.guard n))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
