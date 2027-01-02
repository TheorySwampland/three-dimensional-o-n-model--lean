module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
import Mathlib.Tactic.Positivity

/-! A fixed outer bridge multiplies the entire discounted sequence of inner inverses. Since the operation is pointwise linear on that sequence it respects the same advance and the same discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Ordinary

variable {X A G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {Q : Family ℕ X (Flow.Seq G)} {D : ℕ → Family ℕ X G}
    (M : A →L[ℝ] G →L[ℝ] H)

theorem lift_bound (x : A) (y : Flow.Seq G) (i : ℕ) :
    ‖M x (y i)‖ ≤ ‖M‖ * ‖x‖ * ‖y‖ :=
  ((M x).le_opNorm _).trans
    (mul_le_mul (M.le_opNorm _) (y.norm_apply i) (norm_nonneg _) (by positivity))

def lift : A →L[ℝ] Flow.Seq G →L[ℝ] Flow.Seq H :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => Flow.Seq.of (fun i => M x (y i)) _ (lift_bound M x y))
      (fun x x' y => Flow.Seq.ext fun i => by
        change M (x+x') (y i) = M x (y i) + M x' (y i)
        rw [map_add,_root_.add_apply])
      (fun c x y => Flow.Seq.ext fun i => by
        change M (c • x) (y i) = c • M x (y i)
        rw [map_smul,_root_.smul_apply])
      (fun x y y' => Flow.Seq.ext fun i => map_add (M x) (y i) (y' i))
      (fun c x y => Flow.Seq.ext fun i => map_smul (M x) c (y i))) ‖M‖ fun x y =>
    Flow.Seq.norm_of (by positivity) (lift_bound M x y)

theorem lift_apply (x : A) (y : Flow.Seq G) (i : ℕ) : lift M x y i = M x (y i) := rfl

theorem lift_advance (x : A) (y : Flow.Seq G) (k : ℕ) :
    Fold.advance k (lift M x y) = lift M x (Fold.advance k y) := by
  ext1 i
  rw [advance_apply,lift_apply,lift_apply,advance_apply,map_smul]

set_option maxHeartbeats 1200000

private theorem lift_block {n a b : ℕ} (h : a+b = n) (p : X [×a]→L[ℝ] A)
    (q : X [×b]→L[ℝ] Flow.Seq G) (r : X [×b]→L[ℝ] G)
    (i : ℕ) (t : ℝ) (hq : ∀ z, q z i = t • r z) (x : Fin n → X) :
    Series.block (lift M) h p q x i = t • Series.block M h p r x := by
  let e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let u := (x ∘ e) ∘ Sum.inl
  let v := (x ∘ e) ∘ Sum.inr
  change M (p u) (q v i) = t • M (p u) (r v)
  rw [hq,map_smul]

theorem lift_encoded (p : Family ℕ X A) (hq : Encodes k D Q) :
    Encodes k (fun i => Series.product M p (D i)) (Series.product (lift M) p Q) := by
  intro s n x i
  change Flow.Seq.eval i (Series.product (lift M) p Q s n x) =
    discount k i • Series.product M p (D i) s n x
  simp only [Series.product,_root_.sum_apply,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [dite_eq_left he,dite_eq_left he]
  exact lift_block M (Nat.add_sub_of_le he) _ _ _ i _ (fun z => hq s (n-j) z i) x

theorem lift_modulo {p : Family ℕ X A} (hp : BoundedCoeff l p)
    (hq : Modulo l w v Q (Move.read (Fold.advance k) Q)) :
    Modulo l w v (Series.product (lift M) p Q)
      (Move.read (Fold.advance k) (Series.product (lift M) p Q)) := by
  refine (hq.right (lift M) hp).trans (Close.modulo ?_ v)
  refine Close.of_diag fun s n x => ?_
  change _ = Fold.advance k (Series.product (lift M) p Q s n (fun _ => x))
  rw [Series.diag,Series.diag,map_sum]
  exact sum_congr rfl fun _ _ => (lift_advance M _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
