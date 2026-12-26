module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Coin
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Result

/-! Successive visits with a single final pass through all unread coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] [DecidableEq C] {R m : ℕ}

abbrev Sample (T C : Type) := Table (Vertex T) C
abbrev Position (T : Type) [Fintype T] := Fin (Fintype.card (Vertex T))
abbrev Row (T : Type) (R : ℕ) [Fintype T] := Slot T R ⊕ₗ Position T
abbrev Index (T : Type) (R m : ℕ) [Fintype T] := Row T R ×ₗ Fin (m+1)

structure Test (T C : Type) [Fintype T] (R m : ℕ) where
  plan : Plan T R
  axes : Fin (m+1) ≃ C
  stop : Tape T R → Slot T R → Set (Sample T C)
  center : Tape T R → Slot T R → Sample T C → ℝ
  charge : Tape T R → Slot T R → Sample T C → ℝ

variable (V : Test T C R m) (ω : Tape T R)

def vertex (i : Position T) := (Fintype.equivFin (Vertex T)).symm i

def start (i : Slot T R) (k : Fin (m+1)) : Index T R m := toLex (Sum.inlₗ i, k)
def last (i : Position T) (k : Fin (m+1)) : Index T R m := toLex (Sum.inrₗ i, k)

def Test.place (i : Slot T R) : Vertex T := .inr (V.plan.site i)
def Test.axis (x : T) : Vertex T × C := (.inr x,V.axes 0)
def Test.coord (i : Slot T R) := V.axis (V.plan.site i)

def Test.pick (i : Slot T R) : Set (Sample T C) :=
  {z | z ∈ V.stop ω i ∧ V.plan.bit ω i = true}

def Test.past (i : Slot T R) (z : Sample T C) : Finset (Vertex T) :=
  Finset.univ.filter fun v => ∃ j < i, V.place j = v ∧ z ∈ V.pick ω j

def Test.rest (v : Vertex T) : Set (Sample T C) :=
  {z | ∀ i, V.place i = v → z ∉ V.pick ω i}

def Test.scheme : Scheme (Index T R m) (Vertex T) C where
  coord j := (Sum.elim V.place vertex (ofLex (ofLex j).1), V.axes (ofLex j).2)
  act j := Sum.elim (V.pick ω) (fun i => V.rest ω (vertex i)) (ofLex (ofLex j).1)

def Test.Y (x : T) (z : Sample T C) := z (V.axis x)

def Test.price (i : Slot T R) := V.plan.p (stage i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
