module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Definition

/-! Glue two independent angle configurations at one root. Extra unused
coordinates allow the same construction when a wired set is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series

open MeasureTheory StatisticalMechanics PhaseDiagram XY

abbrev Node (V : Type) := Option (Option V)
abbrev Triple (V : Type) := Option (Node V)

/-- The character from the first root to the second. -/
def pair (V : Type) : Charge (Node V) := evaluation none / evaluation (some none)

/-- The character between the original endpoints in the three-root graph. -/
def across (V : Type) : Charge (Triple V) :=
  evaluation (some none) / evaluation (some (some none))

variable {V : Type} [DecidableEq V]

/-- Add a separator root, leaving both endpoint roots in place. -/
def wire (F : Finset V) : Node V → Triple V
  | none => some none
  | some none => some (some none)
  | some (some x) => if x ∈ F then none else some (some (some x))

def first (U : Finset V) : Triple V → Node V
  | none => some none
  | some none => none
  | some (some none) => some none
  | some (some (some x)) => if x ∈ U then some (some x) else some none

def second (U : Finset V) : Triple V → Node V
  | none => none
  | some none => none
  | some (some none) => some none
  | some (some (some x)) => if x ∈ U then none else some (some x)

/-- Each side is rotated by the opposite separator angle. -/
def glue (U : Finset V) : ((Node V → Circle) × (Node V → Circle)) →* (Triple V → Circle) where
  toFun z i := z.1 (first U i) * z.2 (second U i)
  map_one' := by funext i; exact one_mul _
  map_mul' := by
    intro z w
    funext i
    exact mul_mul_mul_comm _ _ _ _

private theorem continuous_glue (U : Finset V) : Continuous (glue U) :=
  continuous_pi fun i => ((continuous_apply (first U i)).comp continuous_fst).mul
    ((continuous_apply (second U i)).comp continuous_snd)

private theorem surjective_glue (U : Finset V) : Function.Surjective (glue U) := by
  intro y
  let a : Node V → Circle
    | none => y (some none) / y none
    | some none => 1
    | some (some x) => y (some (some (some x))) / y none
  let b : Node V → Circle
    | none => y none
    | some none => y (some (some none))
    | some (some x) => y (some (some (some x)))
  refine ⟨(a,b), ?_⟩
  funext i
  rcases i with _ | (_ | (_ | x))
  · exact one_mul _
  · exact div_mul_cancel _ _
  · exact one_mul _
  · by_cases hx : x ∈ U <;> simp [glue, first, second, hx, a, b]

theorem preserving [Fintype V] (U : Finset V) :
    MeasurePreserving (glue U) ((product (Node V)).prod (product (Node V))) (product (Triple V)) :=
  MonoidHom.measurePreserving (continuous_glue U) (surjective_glue U) (by simp)

theorem glue_across (U : Finset V) (z : (Node V → Circle) × (Node V → Circle)) :
    across V (glue U z) = pair V z.1 * pair V z.2 :=
  (div_mul_div_comm (z.1 none) (z.1 (some none)) (z.2 none) (z.2 (some none))).symm

open Ring.Patch (root)

theorem first_angle {U A B F : Finset V} (hb : Disjoint B (U ∪ F))
    (z : (Node V → Circle) × (Node V → Circle)) {x : V} (hx : x ∈ U ∪ F) :
    glue U z (wire F (root A B x)) = z.1 (root A F x) * z.2 none := by
  by_cases ha : x ∈ A
  · simp [root, ha, wire, glue, first, second]
  have hxb := Finset.disjoint_right.mp hb hx
  by_cases hf : x ∈ F
  · simp [root, ha, hxb, hf, wire, glue, first, second]
  have hu := (Finset.mem_union.mp hx).resolve_right hf
  simp [root, ha, hxb, hf, hu, wire, glue, first, second]

theorem second_angle {U A B F : Finset V} (ha : A ⊆ U) (hb : Disjoint B (U ∪ F))
    (z : (Node V → Circle) × (Node V → Circle)) {x : V} (hx : x ∉ U) :
    glue U z (wire F (root A B x)) = z.1 (some none) * z.2 (root F B x) := by
  have hxa : x ∉ A := fun h => hx (ha h)
  by_cases hxb : x ∈ B
  · have hf : x ∉ F := fun h => Finset.disjoint_left.mp hb hxb (Finset.mem_union_right _ h)
    simp [root, hxa, hxb, hf, wire, glue, first, second]
  by_cases hf : x ∈ F
  · simp [root, hxa, hxb, hf, wire, glue, first, second]
  simp [root, hxa, hxb, hf, hx, wire, glue, first, second]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series
