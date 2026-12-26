module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Site

/-! The original-site rotation or the simultaneous rotation of the center and its two leaves. The latter cancels both central couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
variable [DecidableEq V] [DecidableEq E]

def generator (G : Graph N V E) (p : Bool) (i : Side E) (a : Table V E) : ℝ :=
  if a.1 then
    match a.2 with
    | .inl x => if p ∧ corner G.u G.v i = x then 1 else 0
    | .inr (.inl e) => if ¬p ∧ i.1 = e then 1 else 0
    | .inr (.inr j) => if ¬p ∧ i.1 = j.1 then 1 else 0
  else 0

def flag (G : Graph N V E) (p : Bool) (i j : Side E) : ℝ :=
  if same G p i j then 1 else 0

def edgeDegree (G : Graph N V E) (p : Bool) (i : Side E) (a : Link E) : ℝ :=
  if a.1 && a.2.2 then
    if p then flag G p i a.2.1 else -flag G p i a.2.1
  else 0

theorem primary_degree (G : Graph N V E) (p : Bool) (i j : Side E) :
    Degree (generator G p i) (primary G p j) (flag G p i j) := by
  let D := generator G p i
  have he (x : Leaf.Vertex V E) := (Degree.evaluation D (true, x)).div
    (Degree.evaluation D (false, x))
  cases p
  · simpa [D, primary, generator, flag, same] using he (.inr (.inl j.1))
  · simpa [D, primary, generator, flag, same, anchor] using he (.inl (corner G.u G.v j))

theorem primary_self (G : Graph N V E) (p : Bool) (i : Side E) :
    Degree (generator G p i) (primary G p i) 1 := by
  simpa only [flag, ite_eq_left (same_refl G p i)] using primary_degree G p i i

theorem graph_degree (G : Graph N V E) (p : Bool) (i : Side E) (a : Link E) :
    Degree (generator G p i) (graph G a) (edgeDegree G p i a) := by
  have he := (Degree.evaluation (generator G p i) (a.1, Leaf.src G.u G.v a.2)).div
    (Degree.evaluation (generator G p i) (a.1, Leaf.dst V a.2))
  unfold graph
  convert he using 1
  rcases a with ⟨l,j,r⟩
  cases l <;> cases p <;> cases r <;> simp [generator, Leaf.src, Leaf.dst, edgeDegree, flag, same]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
