module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Merge

/-! Keep both observation counts when merging jets on disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}

def union (A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L)
    (P : ℕ → ℕ → ℕ → G) (Q : ℕ → ℕ → ℕ → H) (l k m : ℕ) :=
  splitAt l (fun i j => merge A (P i) (Q j) k m)

theorem Compatible.union_follows (h : Compatible n D E R A)
    {P : ℕ → ℕ → ℕ → G} {Q : ℕ → ℕ → ℕ → H}
    (hP : ∀ l ≤ n, follows n D (P l)) (hQ : ∀ l ≤ n, follows n E (Q l))
    (l : ℕ) (hl : l ≤ n) :
    follows n R (union A P Q l) := by
  intro k hk m
  have he : union A P Q l k = splitAt l (fun i j => merge A (P i) (Q j) k) := by
    funext a
    simp only [union,splitAt,Finset.sum_apply]
  rw [he]
  refine Eq.trans ?_ (through (operator R k m) l (fun i j => merge A (P i) (Q j) k)).symm
  exact Shuffle.congr fun i j hij =>
    h.merge_follows (hP i (by omega)) (hQ j (by omega)) k hk m

theorem follows.unique {P Q : ℕ → ℕ → G} (hP : follows n D P) (hQ : follows n D Q)
    (he : P 0 = Q 0) (hk : k ≤ n) : P k = Q k := by
  induction k with
  | zero => exact he
  | succ k ih =>
    funext m
    rw [hP k hk m,hQ k hk m,ih (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
