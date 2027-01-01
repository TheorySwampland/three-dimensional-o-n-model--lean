module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Lift
import Mathlib.Tactic.Abel

/-! Both the sharp cutoff and the scalar subtraction are determined by the same additive scores at the original legs. -/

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

open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Letter.Period.Magnetic.Short.Free (pins list_pins)
open Flow.Mark (Leg)
open Flow.Mark.Source (list)
variable {J : Type} [CommRing J] [Algebra ℝ J]

abbrev PairScore := ℕ × ℝ

def charge (F : Network.Flow.Frame κ) (N : Tuning κ) (n : ℕ) (y : Point 2) (l : Leg) :
    PairScore := (countAt F N n y l,adjust F N y l)

theorem charge_local : At F N y (charge F N n y) := by
  intro l h
  by_contra h₀
  exact h (Prod.ext (Classical.byContradiction fun hn => h₀ (countAt_local F N n y l hn))
    (Classical.byContradiction fun hn => h₀ (adjust_local F N y l hn)))

def keep (J : Type) [CommRing J] (x : PairScore) : J := if x.1 = 0 then 1 else 0

def cost (c : J) (x : PairScore) := -(x.2 • c)

def coefficient (c : J) (x : PairScore) (v z : J) := keep J x * v + cost c x * z

variable (f : Leg → PairScore) (L H : Space J →ₗ[J] J) (c : J)

def test : Space J →ₗ[J] J := functional fun m =>
  coefficient c (m.map f).sum (H (word J (list id m))) (L (word J (list id m)))

theorem test_word (hw : Plain w) :
    test f L H c (word J w) = coefficient c (score f w) (H (word J w)) (L (word J w)) := by
  have ht : ((pins w).map f).sum = score f w := by
    rw [pins,Multiset.map_map]
    change (∑ i, f (w.2 i).pin) = _
    refine sum_congr rfl fun i _ => ?_
    have hh := hw i
    cases he : w.2 i with
    | inl _ => rfl
    | inr _ => rw [he] at hh; exact (Nat.succ_ne_zero _ hh).elim
  conv_lhs => rw [test,word,functional_finset]
  change coefficient c ((pins w).map f).sum (H (word J (list id (pins w))))
    (L (word J (list id (pins w)))) = _
  rw [ht,list_pins]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
