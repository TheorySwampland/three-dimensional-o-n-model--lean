module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Result

/-! The total is additive and can be taken before changing the disk
or projecting onto the desired spectral subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book

open Finset

variable {k n j N : ℕ} {x : ℂ}
    {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The contribution kept at the leaves, minus every intermediate
charge. The order of the two sums is independent of the branch. -/
def total (k N : ℕ) (leaf : ℕ → E) (fee : ℕ → ℕ → E) : E :=
  (∑ j ∈ range (count k N), leaf j) -
    ∑ n ∈ range (N+1), ∑ j ∈ range (count k n), fee n j

theorem congr {a b : ℕ → E} {p q : ℕ → ℕ → E}
    (ha : ∀ j < count k N, a j = b j)
    (hp : ∀ n ≤ N, ∀ j < count k n, p n j = q n j) :
    total k N a p = total k N b q := by
  refine congrArg₂ (· - ·) (sum_congr rfl fun j hj => ha j (mem_range.mp hj)) ?_
  exact sum_congr rfl fun n hn => sum_congr rfl fun j hj =>
    hp n (Nat.le_of_lt_succ (mem_range.mp hn)) j (mem_range.mp hj)

theorem map (g : E →+ F) (k N : ℕ) (a : ℕ → E) (p : ℕ → ℕ → E) :
    g (total k N a p) = total k N (fun j => g (a j)) (fun n j => g (p n j)) := by
  simp only [total,map_sub,map_sum]

theorem identity (T : Tree k N x) : x = total k N (T.clipped N) T.charge := T.identity

theorem telescope {α : Type*} (hk : 0 < k) (N : ℕ) (D : ℝ → Set α) (f : Set α → ℂ)
    (W : ℕ → ℕ → Set α) :
    f (D (2*Real.pi)) - f (D 0) = total k N (Fan.increment k D f W N)
      (fun n j => Fan.difference f
        (D (Fan.angle k n j)) (D (Fan.angle k n (j+1))) (W n j) (Fan.parent W n j)) := by
  refine (identity (Fan.partition hk N D f W rfl)).trans (congr (fun _ _ => rfl) ?_)
  exact fun n _ j _ => Fan.charge hk N D f W rfl n j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Book
end
