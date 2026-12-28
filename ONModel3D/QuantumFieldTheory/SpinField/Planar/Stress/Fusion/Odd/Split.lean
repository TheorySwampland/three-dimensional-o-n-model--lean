module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-!
# The two tagged subwords of a folded reading

After reordering the assignments, one copy is a packet and the
other is its complement. The estimate can use either orientation
without affecting the exterior averaging.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Probe (assign)

def Mixed (U V : Legs) : Prop :=
  0 < (tags true U).length + (tags true V).length ∧
  0 < (tags false U).length + (tags false V).length

theorem tags_subset (U : Legs) (b : Bool) : tags b U ⊆ U.map Prod.snd :=
  ((List.filter_sublist (l := U) (p := fun i : Bool × Site => i.1 == b)).map Prod.snd).subset

theorem split_perm (U : Legs) :
    U.Perm (back (tags false U) ++ pack (tags true U)) := by
  induction U with
  | nil => exact .refl _
  | cons a U ih =>
    rcases a with ⟨(_ | _),x⟩ <;> simp [Terminal.tags_cons, back, Gate.pack]
    · exact ih
    · exact (ih.cons _).trans List.perm_middle.symm

variable (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (L : ℝ) (P N : List Site)

theorem transfer (A B X Y : List Site) :
    foldedAt S ν z n Γ L P N (back A ++ pack X) (back B ++ pack Y) =
      foldedAt S ν z n Γ L P N (back X ++ pack A) (back Y ++ pack B) := by
  rw [← folded_swap_at]
  have h (A B : List Site) : Free.swap (back A ++ pack B) = pack A ++ back B := by
    have he (U V : Legs) : Free.swap (U ++ V) = Free.swap U ++ Free.swap V := List.map_append
    rw [he, swap_back, swap_pack]
  rw [h,h]
  exact folded_perm_at S ν z n Γ L P N List.perm_append_comm List.perm_append_comm

private theorem all_pack (A : List Site) : assign A (fun _ => true) = pack A := by
  unfold Gate.pack
  conv => rhs; arg 2; rw [← List.ofFn_get A]
  rw [List.map_ofFn]
  rfl

theorem full_block (p q : Site) (A B : List Site) :
    foldedAt S ν z n Γ L P N ((true,p)::(true,q)::assign A (fun _ => true))
      (assign B (fun _ => true)) =
    foldedAt S ν z n Γ L P N (pack (p::q::A)) (pack B) := by rw [all_pack, all_pack]; rfl

private theorem some_back (A : List Site) {σ : Fin A.length → Bool}
    (hσ : σ ≠ fun _ => true) : 0 < (tags false (assign A σ)).length := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hσ
  have hf : σ i = false := Bool.eq_false_of_not_eq_true hi
  have hm : (false, A.get i) ∈ assign A σ := List.mem_ofFn.mpr ⟨i,by simp [hf]⟩
  exact List.length_pos_of_mem (show A.get i ∈ tags false (assign A σ) from
    List.mem_map.mpr ⟨(false,A.get i),List.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩)

theorem mixed_same (p q : Site) (A B : List Site)
    (s : (Fin A.length → Bool) × (Fin B.length → Bool))
    (hs : s ≠ (fun _ => true, fun _ => true)) :
    Mixed ((true,p)::(true,q)::assign A s.1) (assign B s.2) := by
  simp only [Mixed,Terminal.tags_cons,ite_true,Bool.true_eq_false,ite_false,List.length_cons]
  by_cases h : s.1 = fun _ => true
  · have hh := some_back B (σ := s.2) (fun h' => hs (Prod.ext h h'))
    omega
  have hh := some_back A h
  omega

theorem mixed_split (p q : Site) (U V : Legs) : Mixed ((true,p)::(false,q)::U) V := by
  simp only [Mixed,Terminal.tags_cons,ite_true,Bool.true_eq_false,Bool.false_eq_true,
    ite_false,List.length_cons]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
