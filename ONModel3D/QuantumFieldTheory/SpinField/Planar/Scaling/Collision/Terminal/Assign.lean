module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Count assignments by the size of the first subword. For a repeated
site this size determines both subwords without a permutation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Replica (tags)
open Replica.Probe (assign assign_length mem_assign)

variable {I : Type}

theorem sum_tags_length (p : List I) (H : ℕ → ℝ) :
    (∑ σ, H (tags true (assign p σ)).length) =
      ∑ i ∈ Finset.range (p.length + 1), (p.length.choose i : ℝ) * H i := by
  induction p generalizing H with
  | nil =>
    rw [sum_assign_nil (fun s => H (tags true s).length)]
    simp [tags]
  | cons x p ih =>
    rw [sum_assign_cons x p (fun s => H (tags true s).length), List.length_cons,
      Finset.sum_choose_succ_mul (fun i _ => H i) p.length]
    simp only [tags_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih H, ih (fun i => H (i+1))]

theorem sum_tags_lengths (p : List I) (H : ℕ → ℕ → ℝ) :
    (∑ σ, H (tags true (assign p σ)).length (tags false (assign p σ)).length) =
      ∑ i ∈ Finset.range (p.length + 1), (p.length.choose i : ℝ) * H i (p.length - i) := by
  simp only [tags_false_length, assign_length]
  exact sum_tags_length p (fun i => H i (p.length - i))

theorem tags_replicate (b : Bool) (k : ℕ) (x : I) (σ : Fin (List.replicate k x).length → Bool) :
    tags b (assign (List.replicate k x) σ) =
      List.replicate (tags b (assign (List.replicate k x) σ)).length x := by
  refine List.eq_replicate_of_mem fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  exact (List.mem_replicate.mp (mem_assign (List.mem_filter.mp ha).1)).2

theorem sum_tags_replicate (k : ℕ) (x : I) (H : List I → List I → ℝ) :
    (∑ σ, H (tags true (assign (List.replicate k x) σ))
      (tags false (assign (List.replicate k x) σ))) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        H (List.replicate i x) (List.replicate (k-i) x) := by
  have h := sum_tags_lengths (List.replicate k x)
    (fun i j => H (List.replicate i x) (List.replicate j x))
  simp only [List.length_replicate] at h
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans h
  exact congrArg₂ H (tags_replicate true k x σ) (tags_replicate false k x σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
