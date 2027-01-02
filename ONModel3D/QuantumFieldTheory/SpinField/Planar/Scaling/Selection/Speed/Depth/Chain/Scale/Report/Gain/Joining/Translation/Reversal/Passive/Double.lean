module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Step

/-! Both active regions evolve. A superfluous tag from the other region is discarded before the two visited sets are combined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u u u X Y (X ∪ Y)) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ C)
    {K : ℝ} (R : Bare F u r (X ∪ Y) η θ K)
local notation "A₁" => Mark F u r X
local notation "A₂" => Mark F u r Y
set_option maxHeartbeats 500000

def joined (p : A₁ × A₂) : Mark F u r (X ∪ Y) :=
  (p.1.1 ∪ p.2.1,h.joined (p.1.2,p.2.2))

theorem measurable_joined : Measurable (joined (F := F) h) :=
  ((measurable_of_countable (fun p : Finset Site × Finset Site => p.1 ∪ p.2)).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    (h.measurable_joined.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

def payment (a : Wide) (p : A₁ × A₂) :=
  if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y then RoomFor.factor a (p.1.2,p.2.2) else 0

theorem measurable_payment (a : Wide) :
    Measurable (payment (F := F) (u := u) (r := r) (X := X) (Y := Y) a) :=
  Measurable.ite (((measurable_fst.comp measurable_fst)
    (Set.to_countable {s : Finset Site | s ⊆ X}).measurableSet).inter
      ((measurable_fst.comp measurable_snd)
        (Set.to_countable {s : Finset Site | s ⊆ Y}).measurableSet))
    ((RoomFor.measurable_factor a).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    measurable_const

theorem payment_le (a : Wide) (p : A₁ × A₂) : |payment a p| ≤ 1 := by
  unfold payment
  split
  · exact RoomFor.factor_le a _
  rw [abs_zero]
  exact zero_le_one

def both (a : Wide) (f : Table.Map (Mark F u r (X ∪ Y))) : Table.Map (A₁ × A₂) :=
  N.pull (joined h) (payment a) (measurable_joined h) (measurable_payment a)
    zero_le_one (payment_le a) f

theorem both_apply (a : Wide) (f : Table.Map (Mark F u r (X ∪ Y))) (x : A₁) (y : A₂) :
    both h a f (x,y) =
      if x.1 ⊆ X ∧ y.1 ⊆ Y then
        RoomFor.factor a (x.2,y.2) * f (x.1 ∪ y.1,h.joined (x.2,y.2))
      else 0 := by
  rw [both,N.pull_apply,payment,ite_mul,zero_mul]
  rfl

structure Double : Prop where
  symmetric : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val →
    ∀ i (f : Table.Map (Mark F u r (X ∪ Y))), Legal (X ∪ Y) a f →
    ∀ w z : Mark F u r (X ∪ Y), w.1 = z.1 → nodes w.2.val = nodes z.2.val →
      Slot.price F a.val w.2.val * N.eval _ (R.visit a i w) f =
        Slot.price F a.val z.2.val * N.eval _ (R.visit a i z) f
  insert : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val →
    ∀ i (f : Table.Map (Mark F u r (X ∪ Y))), Legal (X ∪ Y) a f →
    ∀ x : A₁, x.1 ⊆ X → ∀ y : A₂, y.1 ⊆ Y →
      N.eval _ (N.product (D.visit a i x) (N.dirac y)) (both h a f) +
      N.eval _ (N.product (N.dirac x) (E.visit a i y)) (both h a f) =
        RoomFor.factor a (x.2,y.2) *
          N.eval _ (R.visit a i (x.1 ∪ y.1,h.joined (x.2,y.2))) f

def Joins (θ : Wide) (P : ℕ → N A₁) (Q : ℕ → N A₂)
    (U : ℕ → N (Mark F u r (X ∪ Y))) : Prop :=
  ∀ l f, Legal (X ∪ Y) θ f → N.eval _ (U l) f =
    ∑ i ∈ range (l+1), N.eval _ (N.product (P i) (Q (l-i))) (both h θ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
