module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Factor

/-! A split jet gives the exact coefficient of the global weighted read, before the scalar cancellation. -/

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
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {T : ℕ → G →ₗ[ℝ] U} {S : ℕ → H →ₗ[ℝ] V} {B : ℕ → L →ₗ[ℝ] W}
    {J : U →ₗ[ℝ] V →ₗ[ℝ] W}
open Acceleration.Start (weightedRead)

theorem weighted (t : ℝ) (B : ℕ → L →ₗ[ℝ] W) (Y : ℕ → ℕ → ℕ → L)
    (F : W →ₗ[ℝ] ℝ) (R : ℕ → ℕ → L →ₗ[ℝ] ℝ) {a j : ℕ}
    (hr : ∀ k ≤ a, ∀ x, F (B k x) = R k j x) :
    F (coefficient t B Y a) = weightedRead R Y t a j := by
  simp only [coefficient,final,splitAt,evaluate,map_sum,map_smul,smul_eq_mul,weightedRead,sign]
  refine sum_congr rfl fun l _ => congrArg (_ * ·) (sum_congr rfl fun k hk => ?_)
  rw [hr k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans (Nat.sub_le a l))]

theorem Preserves.read_factor (h : Preserves A T S B J n)
    (t : ℝ) (P : ℕ → ℕ → ℕ → G) (Q : ℕ → ℕ → ℕ → H)
    (F : W →ₗ[ℝ] ℝ) (R : ℕ → ℕ → L →ₗ[ℝ] ℝ) {a j : ℕ} (ha : a ≤ n)
    (hr : ∀ k ≤ a, ∀ x, F (B k x) = R k j x) :
    F (series J (coefficient t T P) (coefficient t S Q) a) =
      weightedRead R (union A P Q) t a j := by
  rw [← h.factor t P Q ha]
  exact weighted t B _ F R hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
