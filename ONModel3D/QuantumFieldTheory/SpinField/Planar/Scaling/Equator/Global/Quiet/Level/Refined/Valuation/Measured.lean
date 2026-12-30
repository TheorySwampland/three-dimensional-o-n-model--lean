module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Conditional
import Mathlib.Tactic.Linarith

/-! Conditional information on a finite partition. Only the readings
with one atom at each end need a finiteness estimate. The chain rule
gives finiteness for every larger pair with the same separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop} {q : ι → ι → Finset ι → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {A B : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H}

structure Partition (M : Finset ι → VonNeumannAlgebra H) : Prop where
  matrix : ∀ A, Approximable (M A)
  local_comm : ∀ {A B}, Disjoint A B → Apart (M A) (M B)
  union : ∀ A B, M (A ∪ B) = join (M A) (M B)

/-- Information measured on A after adding B to the given part U. -/
def observed (M : Finset ι → VonNeumannAlgebra H) (x : H) (U A B : Finset ι) :=
  chargeAt x (M U) (M (U ∪ B)) (M A)

theorem Partition.swap (m : Partition M) (hx : ‖x‖ = 1)
    (hu : Disjoint U A) (hv : Disjoint U B) (hd : Disjoint A B) :
    observed M x U A B = observed M x U B A := by
  rw [observed,observed,m.union,m.union]
  exact (m.matrix U).symmetry hx (m.matrix B) (m.matrix A)
    (m.local_comm hv) (m.local_comm hu) (m.local_comm hd.symm)

theorem Partition.empty (m : Partition M) (hx : ‖x‖ = 1)
    (hv : Disjoint U B) : observed M x U ∅ B = 0 := by
  rw [m.swap hx (disjoint_empty_right _) hv (disjoint_empty_left _),observed,union_empty]
  exact le_antisymm (chargeAt_le fun _ _ _ => by simp [change]) bot_le

variable [TopologicalSpace.SeparableSpace H]

theorem Partition.add (m : Partition M) (hx : ‖x‖ = 1)
    (hu : Disjoint U (insert i A)) (hv : Disjoint U B)
    (hd : Disjoint (insert i A) B) (hi : i ∉ A) :
    observed M x U (insert i A) B = observed M x U A B + observed M x (U ∪ A) {i} B := by
  obtain ⟨hiu,hua⟩ := disjoint_insert_right.mp hu
  obtain ⟨hib,hab⟩ := disjoint_insert_left.mp hd
  have he := (m.matrix U).arm_split hx (m.matrix B) (m.matrix A) (m.matrix {i})
    (m.local_comm hv) (m.local_comm hua)
    (m.local_comm (disjoint_singleton_right.mpr hiu)) (m.local_comm hab.symm)
    (m.local_comm (disjoint_singleton_right.mpr hib))
    (m.local_comm (disjoint_singleton_right.mpr hi))
  simp only [← m.union,union_singleton] at he
  exact he

theorem Cut.disjoint (c : Cut test ok U A B) (d : Separation test wide) : Disjoint A B :=
  disjoint_left.mpr fun i hi hj => d.different (c.apart i hi i hj) rfl

structure Finite (test : ι → ι → Prop) (ok : Finset ι → Prop)
    (M : Finset ι → VonNeumannAlgebra H) (x : H) : Prop where
  sub : ∀ {U S}, ok S → U ⊆ S → ok U
  atoms : ∀ {U i j}, Cut test ok U {i} {j} → observed M x U {i} {j} ≠ ⊤

theorem Finite.single (f : Finite test ok M x) (m : Partition M) (d : Separation test wide)
    (hx : ‖x‖ = 1) (c : Cut test ok U A {j}) : observed M x U A {j} ≠ ⊤ := by
  induction A using Finset.induction_on generalizing U with
  | empty => rw [m.empty hx c.right]; exact ENNReal.zero_ne_top
  | @insert i A hi ih =>
    rw [m.add hx c.left c.right (c.disjoint d) hi]
    exact ENNReal.add_ne_top.mpr ⟨ih (c.restrict f.sub (subset_insert ..) Subset.rfl),
      f.atoms (c.last hi d)⟩

theorem Finite.groups (f : Finite test ok M x) (m : Partition M) (d : Separation test wide)
    (hx : ‖x‖ = 1) (c : Cut test ok U A B) : observed M x U A B ≠ ⊤ := by
  induction A using Finset.induction_on generalizing U with
  | empty => rw [m.empty hx c.right]; exact ENNReal.zero_ne_top
  | @insert i A hi ih =>
    have h := c.last hi d
    rw [m.add hx c.left c.right (c.disjoint d) hi,m.swap hx h.left h.right (h.disjoint d)]
    exact ENNReal.add_ne_top.mpr ⟨ih (c.restrict f.sub (subset_insert ..) Subset.rfl),
      f.single m d hx (h.swap d)⟩

theorem Finite.rule (f : Finite test ok M x) (m : Partition M) (d : Separation test wide)
    (hx : ‖x‖ = 1) :
    Rule test ok (fun U A B => (observed M x U A B).toReal) := by
  refine ⟨f.sub,fun c => ?_,fun c => ?_,fun c hi => ?_⟩
  · rw [m.empty hx c.right,ENNReal.toReal_zero]
  · rw [m.swap hx c.left c.right (c.disjoint d)]
  · rw [m.add hx c.left c.right (c.disjoint d) hi,ENNReal.toReal_add
      (f.groups m d hx (c.restrict f.sub (subset_insert ..) Subset.rfl))
      (f.groups m d hx (c.last hi d))]

theorem Partition.primitive (m : Partition M) (d : Separation test wide)
    (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (f : Finite test ok M x) (g : Finite test ok M Ω) :
    ∃ a : Finset ι → ℝ, ∀ U A B, Cut wide ok U A B →
      four a U A B = (observed M x U A B).toReal - (observed M Ω U A B).toReal +
        four (fun S => Corner.Mix.reading (M S) x Ω) U A B := by
  obtain ⟨u,_,hu⟩ := (f.rule m d hx).exists_primitive d
  obtain ⟨v,_,hv⟩ := (g.rule m d hΩ).exists_primitive d
  refine ⟨fun S => u S - v S + Corner.Mix.reading (M S) x Ω,fun U A B h => ?_⟩
  rw [← hu U A B h,← hv U A B h]
  simp only [four]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
