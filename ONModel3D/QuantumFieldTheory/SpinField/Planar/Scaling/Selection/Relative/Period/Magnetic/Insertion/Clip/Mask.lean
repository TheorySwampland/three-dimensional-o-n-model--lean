module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Listen
import Mathlib.Tactic.Abel

/-! The score on ordinary words is the sharp-hole indicator plus one unit of mass for each pin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Letter.Period.Magnetic.Short (locations)
open Flow.Mark (Leg)
variable {J : Type} [CommRing J] [Algebra ℝ J]
    (F N n)

theorem score_fst (f : Leg → PairScore) (w : Family) :
    (score f w).1 = score (fun l => (f l).1) w := by
  rw [score,score,Prod.fst_sum]
  exact sum_congr rfl fun i _ => by cases w.2 i <;> rfl

theorem score_snd (f : Leg → PairScore) (w : Family) :
    (score f w).2 = score (fun l => (f l).2) w := by
  rw [score,score,Prod.snd_sum]
  exact sum_congr rfl fun i _ => by cases w.2 i <;> rfl

theorem plain_score [AddCommMonoid T] (f : Leg → T) (hp : Plain w) :
    score f w = ∑ i, f (w.2 i).pin := by
  refine sum_congr rfl fun i _ => ?_
  have hh := hp i
  cases he : w.2 i with
  | inl _ => rfl
  | inr _ => rw [he] at hh; exact (Nat.succ_ne_zero _ hh).elim

local notation "Q₀" => charge F N n y

theorem charge_zero (hp : Plain w) :
    (score Q₀ w).1 = 0 ↔ ∀ i, width F N n * (w.2 i).first < radius (y-locations w i) := by
  rw [score_fst]
  change score (countAt F N n y) w = 0 ↔ _
  rw [plain_score _ hp]
  have hh i := countAt_zero F N n y (w.2 i).pin
  have hz (i : Fin w.1) : (countAt F N n y (w.2 i).pin = 0) ↔
      width F N n * (w.2 i).first < radius (y-locations w i) := by
    rw [hh]
    unfold locations
    cases w.2 i <;> rfl
  constructor
  · intro h i
    exact (hz i).mp (Nat.eq_zero_of_le_zero (le_trans
      (Finset.single_le_sum (f := fun j => countAt F N n y (w.2 j).pin) (fun _ _ => Nat.zero_le _)
        (mem_univ i)) h.le))
  intro h
  exact sum_eq_zero fun i _ => (hz i).mpr (h i)

theorem charge_mass (hp : Plain w) :
    (score Q₀ w).2 = ∑ i, unitTest F N (socket (w.2 i)) y := by
  rw [score_snd,plain_score _ hp]
  refine sum_congr rfl fun i _ => ?_
  cases w.2 i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
