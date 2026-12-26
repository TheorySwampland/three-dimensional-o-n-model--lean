module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Field

/-! Phase differences and the two shifts by a terminal angle.
The boolean `p` selects the original site when true and the center when false. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}

def primary (G : Graph N V E) (p : Bool) (i : Leaf.Side E) : XY.Charge (Table V E) :=
  if p then anchor (Leaf.corner G.u G.v i) 1
  else XY.evaluation (true, .inr (.inl i.1)) / XY.evaluation (false, .inr (.inl i.1))

def shifted (G : Graph N V E) (p r : Bool) (i : Leaf.Side E) : XY.Charge (Table V E) :=
  if r then primary G p i * graph G (true, Leaf.k i)
  else primary G p i / graph G (true, Leaf.k i)

def same (G : Graph N V E) (p : Bool) (i j : Side E) : Prop :=
  if p then corner G.u G.v i = corner G.u G.v j else i.1 = j.1

instance sameDecidable [DecidableEq V] [DecidableEq E] (G : Graph N V E)
    (p : Bool) (i j : Side E) : Decidable (same G p i j) := by
  cases p <;> simp only [same, Bool.false_eq_true, ite_true, ite_false] <;> infer_instance

def near [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph N V E) (p : Bool)
    (i : Side E) := Finset.univ.filter (fun j => same G p i j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
