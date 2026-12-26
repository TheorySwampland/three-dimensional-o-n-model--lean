module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Sample

/-! Group the independent replica assignments by the number of sites
in the first replica. A permutation invariant reading needs only the
two resulting subwords, sampled separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Cloud (legs sample)
open Collision.Evolution (draw combine)
open Replica (tags)
open Replica.Free (Dose Legs)
open Replica.Probe (assign)

private theorem perm_split (p : Legs) :
    p.Perm (legs true (tags true p) ++ legs false (tags false p)) := by
  induction p with
  | nil => exact .refl _
  | cons l p ih =>
    rcases l with ⟨(_ | _), x⟩ <;> simp [Terminal.tags_cons, legs]
    · exact (ih.cons _).trans List.perm_middle.symm
    · exact ih

theorem fold_draw (x : Dose) (n : ℕ) {F : Legs → ℝ}
    (hf : ∀ {p q : Legs}, p.Perm q → F p = F q) :
    fold x n F =
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * draw x i (n-i) F) / 2^n := by
  let H (p q : List Site) := F (legs true p ++ legs false q)
  calc
    fold x n F = sample (List.replicate n x) (fun p =>
        ∑ σ, H (tags true (assign p σ)) (tags false (assign p σ))) / 2^n := by
      rw [fold, div_eq_mul_inv, ← Cloud.sample_mul]
      refine Cloud.sample_congr fun p hp => ?_
      rw [div_eq_mul_inv]
      refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun σ _ => hf (perm_split (assign p σ))) ?_
      rw [hp.length_eq, List.length_replicate]
    _ = _ := by
      rw [Odd.sample_tags, Terminal.sum_tags_replicate n x
        (fun P Q => sample P fun p => sample Q (H p))]
      rfl

theorem fold_two (x : Dose) {F : Legs → ℝ}
    (hf : ∀ {p q : Legs}, p.Perm q → F p = F q) :
    fold x 2 F = combine false 0 left (fun i j => draw x i j F) / 4 := by
  rw [fold_draw x 2 hf]
  norm_num [Finset.sum_range_succ, combine, Evolution.weight, left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
