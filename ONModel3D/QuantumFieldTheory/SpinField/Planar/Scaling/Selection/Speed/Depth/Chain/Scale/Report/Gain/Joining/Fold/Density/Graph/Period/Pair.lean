module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Repeat
import Mathlib.Tactic.Positivity

/-! Multiply two sequences of samples with the same moving index. Halving the block size keeps the resulting map bounded even when both inputs carry their own discounts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq A)} {Q : Family ℕ X (Flow.Seq B)}
    {D : ℕ → Family ℕ X A} {H : ℕ → Family ℕ X B}
    (M : A →L[ℝ] B →L[ℝ] C)

def rebate (k i : ℕ) : ℝ := (1/2:ℝ)^((i/k)%2)

theorem rebate_discount (k i : ℕ) :
    rebate k i * discount (2*k) i * discount (2*k) i = discount k i := by
  unfold rebate discount
  rw [Nat.mul_comm 2 k,← Nat.div_div_eq_div_mul,← pow_add,← pow_add,
    Nat.add_assoc,← two_mul,Nat.mod_add_div]

theorem rebate_bound (k i : ℕ) : ‖rebate k i‖ ≤ 1 := by
  rw [rebate,Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem pair_bound (k : ℕ) (p : Flow.Seq A) (q : Flow.Seq B) (i : ℕ) :
    ‖rebate k i • M (p i) (q i)‖ ≤ ‖M‖ * ‖p‖ * ‖q‖ := by
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rebate_bound k i)).trans ?_
  exact ((M (p i)).le_opNorm _).trans
    (mul_le_mul ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (p.norm_apply i) (norm_nonneg _))) (q.norm_apply i) (norm_nonneg _) (by positivity))

def pair (k : ℕ) : Flow.Seq A →L[ℝ] Flow.Seq B →L[ℝ] Flow.Seq C :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun p q => Flow.Seq.of (fun i => rebate k i • M (p i) (q i)) _
      (pair_bound M k p q))
      (fun p p' q => Flow.Seq.ext fun i => by
        change rebate k i • M (p i + p' i) (q i) =
          rebate k i • M (p i) (q i) + rebate k i • M (p' i) (q i)
        rw [map_add,_root_.add_apply,smul_add])
      (fun c p q => Flow.Seq.ext fun i => by
        change rebate k i • M (c • p i) (q i) = c • rebate k i • M (p i) (q i)
        rw [map_smul,_root_.smul_apply,smul_comm])
      (fun p q q' => Flow.Seq.ext fun i => by
        change rebate k i • M (p i) (q i + q' i) =
          rebate k i • M (p i) (q i) + rebate k i • M (p i) (q' i)
        rw [map_add,smul_add])
      (fun c p q => Flow.Seq.ext fun i => by
        change rebate k i • M (p i) (c • q i) = c • rebate k i • M (p i) (q i)
        rw [map_smul,smul_comm])) ‖M‖ fun p q =>
    Flow.Seq.norm_of (by positivity) (pair_bound M k p q)

theorem pair_apply (k : ℕ) (p : Flow.Seq A) (q : Flow.Seq B) (i : ℕ) :
    pair M k p q i = rebate k i • M (p i) (q i) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
