module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Delay
import Mathlib.Tactic.Positivity

/-! The weight of the letter at lag n is 2^(-⌊n/k⌋), for a period
of length k. Passing the boundary of one period restores a factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gain (a k : ℕ) : ℝ := if a = k then 2 else 1

theorem gain_bound (a k : ℕ) : ‖gain a k‖ ≤ 2 := by
  unfold gain
  split <;> norm_num

theorem select_bound (t a : ℕ → ℕ) (k : ℕ) (v : Flow.Seq E) (i : ℕ) :
    ‖gain (a i) k • v (t i)‖ ≤ 2 * ‖v‖ := by
  rw [norm_smul]
  exact mul_le_mul (gain_bound _ _) (v.norm_apply _) (norm_nonneg _) zero_le_two

def select (t a : ℕ → ℕ) (k : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun v => Flow.Seq.of (fun i => gain (a i) k • v (t i)) _ (select_bound t a k v),
      fun x y => by
        ext1 i
        exact smul_add (gain (a i) k) (x (t i)) (y (t i))⟩,
      fun c x => by
        ext1 i
        exact smul_comm (gain (a i) k) c (x (t i))⟩ 2 fun v =>
      Flow.Seq.norm_of (by positivity) (select_bound t a k v)

def advance (k : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  select Nat.succ (fun i => i % k + 1) k

def stride (k d : ℕ) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  select (fun i => i*k+d) (fun _ => d) k

theorem stride_apply (k d : ℕ) (v : Flow.Seq E) (i : ℕ) :
    stride k d v i = gain d k • v (i*k+d) := rfl

theorem advance_apply (k : ℕ) (v : Flow.Seq E) (i : ℕ) :
    advance k v i = gain (i%k+1) k • v (i+1) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
