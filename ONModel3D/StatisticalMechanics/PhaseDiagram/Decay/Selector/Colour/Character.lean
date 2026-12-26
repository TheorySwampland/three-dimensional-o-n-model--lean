module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Mirror
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Three spin components suffice to assign the characters of the cyclic group of
order three. The diagonal tensors at nonzero charges are traceless. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open scoped ComplexConjugate
open scoped Classical ENNReal Topology

variable {N : ℕ+} {V : Type} {p q : ZMod 3}

/-- A choice of three different spin components. -/
abbrev Frame (N : ℕ+) := ZMod 3 ↪ Fin N

theorem frame (hN : 3 ≤ N.val) : Nonempty (Frame N) :=
  Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card, Fintype.card_fin])

/-- Character of one charge at one spin component. -/
def chi (p a : ZMod 3) : ℂ := ZMod.stdAddChar (a * p)

theorem chi_add (p q a : ZMod 3) : chi (p + q) a = chi p a * chi q a := by
  rw [chi, mul_add, AddChar.map_add_eq_mul]
  rfl

theorem chi_zero (a : ZMod 3) : chi 0 a = 1 := by rw [chi, mul_zero, AddChar.map_zero_eq_one]

theorem chi_neg (p a : ZMod 3) : chi (-p) a = conj (chi p a) := by
  rw [chi, mul_neg, AddChar.map_neg_eq_conj]
  rfl

theorem chi_prod (c : V → ZMod 3) (S : Finset V) (a : ZMod 3) :
    ∏ v ∈ S, chi (c v) a = chi (∑ v ∈ S, c v) a := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, chi_zero]
  | insert v S hv ih => rw [prod_insert hv, sum_insert hv, chi_add, ih]

theorem chi_sum (p : ZMod 3) : ∑ a, chi p a = if p = 0 then 3 else 0 := by
  rw [show (∑ a, chi p a) = _ from AddChar.sum_mulShift p (ZMod.isPrimitive_stdAddChar 3)]
  rw [ZMod.card]
  split_ifs <;> norm_num

theorem chi_pair (p q : ZMod 3) : ∑ a, chi p a * conj (chi q a) = if p = q then 3 else 0 := by
  simp only [← chi_neg, ← chi_add, ← sub_eq_add_neg, chi_sum, sub_eq_zero]

variable (E : Frame N)

/-- The diagonal matrix entries, extended by zero to the unused components. -/
def color (p : ZMod 3) : Fin N → ℂ := Function.extend E (chi p) 0

theorem color_in (p a : ZMod 3) : color E p (E a) = chi p a :=
  E.injective.extend_apply _ _ _

theorem color_out (p : ZMod 3) {j : Fin N} (hj : j ∉ Set.range E) : color E p j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem color_neg (p : ZMod 3) (j : Fin N) : color E (-p) j = conj (color E p j) := by
  by_cases hj : j ∈ Set.range E
  · obtain ⟨a, rfl⟩ := hj
    rw [color_in, color_in, chi_neg]
  · rw [color_out E _ hj, color_out E _ hj, map_zero]

theorem color_sum (hp : p ≠ 0) : ∑ j, color E p j = 0 := by
  rw [← Fintype.sum_of_injective E E.injective (chi p) (color E p)
    (fun _ hj => color_out _ _ hj) (fun _ => (color_in _ _ _).symm), chi_sum, ite_eq_right hp]

theorem color_closed (c : V → ZMod 3) {S : Finset V} (hS : S.Nonempty) :
    ∑ j, ∏ v ∈ S, color E (c v) j = if ∑ v ∈ S, c v = 0 then 3 else 0 := by
  rw [← chi_sum]
  refine (Fintype.sum_of_injective E E.injective _ _ ?_ ?_).symm
  · obtain ⟨v, hv⟩ := hS
    exact fun _ hj => prod_eq_zero hv (color_out _ _ hj)
  · intro a
    rw [← chi_prod]
    exact prod_congr rfl fun _ _ => (color_in _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
