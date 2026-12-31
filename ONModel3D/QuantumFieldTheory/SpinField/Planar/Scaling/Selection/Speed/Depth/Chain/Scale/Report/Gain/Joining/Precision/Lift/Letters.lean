module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Restore

/-! The sum over all letter assignments is exactly the gas without
letters. Each modified support contributes its own sum, while the
unused cells contribute one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Function Reference
open scoped Classical

variable {X B A I : Type*} [Fintype B] [CommSemiring A]
    {U : I → Finset X} {G : Gas I} {s t : Finset I} {c : Finset X}
    {p : X → B → A}

def plain (p : X → B → A) (S : Finset X) (x : X → B) :=
  ∏ i ∈ S, p i (x i)

theorem sum_plain (x : X → B) (S : Finset X) (p : X → B → A) :
    sumOver x S (plain p S) = ∏ i ∈ S, ∑ b, p i b := by
  rw [← prod_attach S (fun i => ∑ b, p i b)]
  change _ = ∏ i : ↥S, ∑ b, p i.val b
  rw [Fintype.prod_sum (fun i : ↥S => p i.val)]
  refine sum_congr rfl fun y _ => ?_
  unfold plain
  rw [← prod_attach S]
  refine prod_congr rfl fun i _ => ?_
  simp only [updateFinset,dite_eq_left i.property]

omit [Fintype B] in
theorem plain_reads (S : Finset X) : DependsOn (plain p S) S := by
  intro x y h
  exact prod_congr rfl fun i hi => congrArg (p i) (h i hi)

def read (U : I → Finset X) (d : ∀ i, (↥(U i) → B) → A) (i : I) (x : X → B) :=
  d i ((U i).restrict x)

variable (d : ∀ i, (↥(U i) → B) → A)

omit [Fintype B] [CommSemiring A] in
theorem read_support (i : I) : DependsOn (read U d i) (U i) := by
  intro x y h
  exact congrArg (d i) (funext fun z => h z.val z.property)

theorem sum_read (x : X → B) (i : I) :
    sumOver x (U i) (read U d i) = ∑ a, d i a := by
  refine sum_congr rfl fun y _ => congrArg (d i) ?_
  funext z
  change updateFinset x (U i) y z.val = y z
  simp only [updateFinset,dite_eq_left z.property]

def letters (U : I → Finset X) (c : Finset X) (p : X → B → A)
    (d : ∀ i, (↥(U i) → B) → A) (t : Finset I) :=
  (∏ i ∈ t, read U d i) * plain p (c \ t.biUnion U)

theorem sum_letters (x : X → B) (h : Supports G s U c) (ht : t ∈ G.families s)
    (hp : ∀ i, ∑ a, p i a = 1) :
    sumOver x c (letters U c p d t) = ∏ i ∈ t, ∑ a, d i a := by
  have hs : t.biUnion U ⊆ c := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    exact h.inside i ((G.mem_families.mp ht).1 hi) hy
  have hf := fun i (_ : i ∈ t) => read_support d i
  have he := sumOver_mul x (show Disjoint (t.biUnion U) (c \ t.biUnion U) from disjoint_sdiff_self_right)
    (reads_prod t hf) (plain_reads (p := p) _)
  rw [union_sdiff_of_subset hs,sumOver_prod x t hf (h.separate ht),sum_plain] at he
  simpa only [letters,sum_read,hp,prod_const_one,mul_one] using he

theorem sum_partition (x : X → B) (h : Supports G s U c) (hp : ∀ i, ∑ a, p i a = 1) :
    sumOver x c (fun y => ∑ t ∈ G.families s, letters U c p d t y) =
      G.partition (fun i => ∑ a, d i a) s := by
  unfold sumOver
  rw [sum_comm]
  exact sum_congr rfl fun _ ht => sum_letters d x h ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
