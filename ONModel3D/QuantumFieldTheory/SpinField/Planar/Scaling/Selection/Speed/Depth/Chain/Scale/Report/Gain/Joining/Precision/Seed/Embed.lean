module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Clear

/-! Allow a larger graph space for marked calculations. Only
the embedded unmarked sector must agree with the original graph
operation. No inverse on the larger space is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {R : Recipe V G H} {Q : Recipe V A H} {L : G →L[ℝ] A}

structure Embeds (R : Recipe V G H) (Q : Recipe V A H) (L : G →L[ℝ] A) : Prop where
  seed : ∀ l v, Q.seed l v = L (R.seed l v)
  relax : ∀ n, ∀ j < n, ∀ x, (Q.run n).relax j (L x) = L ((R.run n).relax j x)
  insert : ∀ n, ∀ j < n, ∀ i x, (Q.run n).insert j i (L x) = L ((R.run n).insert j i x)
  read : ∀ n, ∀ j ≤ n, ∀ x, Q.read n j (L x) = R.read n j x

theorem Embeds.jet (h : Embeds R Q L) (hk : k ≤ n) (m : ℕ) (v : Fin l → V) :
    (Q.run n).jet (Q.seed l) k m v = L ((R.run n).jet (R.seed l) k m v) := by
  induction k generalizing m with
  | zero =>
    simp only [Operation.jet]
    split
    · exact h.seed _ _
    · exact (map_zero L).symm
  | succ k ih =>
    rw [Operation.jet_successor,Operation.jet_successor,map_add,map_smul,map_sum]
    simp_rw [ih (Nat.le_of_succ_le hk),h.relax n k hk,h.insert n k hk]

theorem Embeds.evaluate (h : Embeds R Q L) (n : ℕ) (t : ℝ) (v : V) :
    Q.series n (fun _ => (t,v)) = R.series n (fun _ => (t,v)) := by
  rw [Recipe.series_eval,Recipe.series_eval]
  refine sum_congr rfl fun l _ => congrArg (fun z => t^(n-l) • z) ?_
  refine sum_congr rfl fun k hk => ?_
  have hk' := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (Nat.sub_le n l)
  rw [h.jet hk',h.read n k hk']

theorem Clears.unmarked {ι : Type} [Fintype ι] {P : ι → Inputs V A}
    (h : Clears P Q) (he : Embeds R Q L) (n : ℕ) (t : ℝ) (v : V) :
    ∑ i, series Q (P i) n (fun _ => (t,v)) = R.series n (fun _ => (t,v)) :=
  (h.series_sum n t v).trans (he.evaluate n t v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
