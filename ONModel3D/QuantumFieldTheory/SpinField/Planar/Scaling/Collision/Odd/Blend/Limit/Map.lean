module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Definition

/-! Pull the sampling map through the average over assignments.
Splitting off the first occurrence keeps the two Boolean sums indexed
by the original lists, even when distinct labels have the same image. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica (tags)
open Replica.Probe (assign mem_assign)
open Terminal (sum_assign_nil sum_assign_cons tags_cons)

variable {I J : Type}

theorem tags_assign_subset (b : Bool) (P : List I) (σ : Fin P.length → Bool) :
    tags b (assign P σ) ⊆ P := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact mem_assign (List.mem_filter.mp ha).1

theorem sum_tags_map (g : I → J) (P : List I) (H : List J → List J → ℝ) :
    (∑ σ, H (tags true (assign (P.map g) σ)) (tags false (assign (P.map g) σ))) =
      ∑ σ, H ((tags true (assign P σ)).map g) ((tags false (assign P σ)).map g) := by
  induction P generalizing H with
  | nil =>
    rw [List.map_nil, sum_assign_nil (fun s => H (tags true s) (tags false s)),
      sum_assign_nil (fun s => H ((tags true s).map g) ((tags false s).map g))]
    rfl
  | cons i P ih =>
    rw [List.map_cons, sum_assign_cons (g i) (P.map g) (fun s => H (tags true s) (tags false s)),
      sum_assign_cons i P (fun s => H ((tags true s).map g) ((tags false s).map g))]
    simp only [tags_cons, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, List.map_cons]
    rw [ih (fun a b => H a (g i :: b)), ih (fun a b => H (g i :: a) b)]

theorem blend_exterior_map (F : List J → List J → ℝ) (g : I → J)
    (A B C D : List J) (P N : List I) :
    blend F A B C D (P.map g) (N.map g) =
      (∑ σ, ∑ τ,
        F (A ++ (tags true (assign P σ)).map g) (B ++ (tags true (assign N τ)).map g) *
        F (C ++ (tags false (assign P σ)).map g) (D ++ (tags false (assign N τ)).map g)) /
        2 ^ (P.length + N.length) := by
  unfold blend
  refine congrArg₂ (· / ·) ?_ (by simp only [List.length_map])
  rw [sum_tags_map g P (fun p q => ∑ τ,
    F (A ++ p) (B ++ tags true (assign (N.map g) τ)) *
      F (C ++ q) (D ++ tags false (assign (N.map g) τ)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact sum_tags_map g N (fun p q =>
    F (A ++ (tags true (assign P σ)).map g) (B ++ p) *
      F (C ++ (tags false (assign P σ)).map g) (D ++ q))

theorem blend_map (F : List J → List J → ℝ) (g : I → J) (A B C D P N : List I) :
    blend F (A.map g) (B.map g) (C.map g) (D.map g) (P.map g) (N.map g) =
      blend (fun p n => F (p.map g) (n.map g)) A B C D P N := by
  rw [blend_exterior_map, blend]
  simp only [List.map_append]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
