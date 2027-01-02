module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reweight all retained visits by the analytic phase discount. A long enough coding block makes the operator contractive without changing any sampling time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology

structure Price (θ : ℝ) (k : ℕ) : Prop where
  small : θ ∈ Set.Ioo (0:ℝ) 1
  period : k ≠ 0
  half : θ^k ≤ 1/2

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {θ : ℝ} {k : ℕ}

theorem priced (h : θ ∈ Set.Ioo (0:ℝ) 1) : ∀ᶠ k in atTop, Price θ k := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.2
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually_le_const (half_pos one_pos)]
    with k hk he
  exact ⟨h,hk.ne',he⟩

def ratio (θ : ℝ) (k i : ℕ) : ℝ := θ^i / Fold.discount k i

theorem Price.bound (h : Price θ k) (i : ℕ) : ‖ratio θ k i‖ ≤ 1 := by
  have ht := h.small.1
  have hd := Fold.discount_pos k i
  rw [ratio,Real.norm_of_nonneg (by positivity),div_le_one hd]
  exact (pow_le_pow_of_le_one ht.le h.small.2.le (Nat.mul_div_le i k)).trans
    ((pow_mul θ k (i/k)).le.trans
      (pow_le_pow_left₀ (pow_pos ht k).le h.half (i/k)))

theorem Price.entry_le (h : Price θ k) (x : Flow.Seq E) (i : ℕ) :
    ‖ratio θ k i • x i‖ ≤ ‖x‖ := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.bound i)).trans (x.norm_apply i)

def scale (h : Price θ k) : Flow.Seq E →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous
    ⟨⟨fun x => Flow.Seq.of (fun i => ratio θ k i • x i) ‖x‖ (h.entry_le x),
      fun x y => Flow.Seq.ext fun i => smul_add (ratio θ k i) (x i) (y i)⟩,
      fun c x => Flow.Seq.ext fun i => smul_comm (ratio θ k i) c (x i)⟩ 1 fun x => by
        rw [one_mul]
        exact Flow.Seq.norm_of (norm_nonneg _) (h.entry_le x)

theorem scale_apply (h : Price θ k) (x : Flow.Seq E) (i : ℕ) :
    scale h x i = ratio θ k i • x i := rfl

theorem scale_read (h : Price θ k) {P : Family ℕ X (Flow.Seq E)} {D : ℕ → Family ℕ X E}
    (hp : Encodes k D P) (s n : ℕ) (x : Fin n → X) (i : ℕ) :
    Move.read (scale h) P s n x i = θ^i • D i s n x := by
  change scale h (P s n x) i = _
  rw [scale_apply,hp s n x i,smul_smul,ratio,div_mul_cancel₀ _ (Fold.discount_pos k i).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
