module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Broadcast
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Orientation
import Mathlib.Tactic

/-! The signed replica perturbation on all sites. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real Set
open scoped NNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {s r D q : ℝ}
variable {u : (ι → ℝ) → ι → ℝ} {L : Matrix κ κ ℝ}

theorem jacobian_oriented {x : ι → ℝ} (s : ℝ) (hd : DifferentiableAt ℝ u x) :
    jacobian (oriented s u) x = orientation s • jacobian u x := by
  have h : HasFDerivAt (oriented s u) (orientation s • fderiv ℝ u x) x :=
    hd.hasFDerivAt.const_smul (orientation s)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacobian_mulVec, h.fderiv, Matrix.smul_mulVec, jacobian_mulVec]
  rfl

variable [Fintype κ]

def displacement (L : Matrix κ κ ℝ) (s : ℝ) (u : (ι → ℝ) → ι → ℝ) (x : κ × ι → ℝ) :
    κ × ι → ℝ := broadcast ι L *ᵥ oriented s (stack κ u) x

def experiment (L : Matrix κ κ ℝ) (s : ℝ) (u : (ι → ℝ) → ι → ℝ) (r : ℝ) :
    (κ × ι → ℝ) → κ × ι → ℝ := shift (broadcast ι L) (oriented s (stack κ u)) r

theorem experiment_apply (L : Matrix κ κ ℝ) (s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (r : ℝ) (x : κ × ι → ℝ) :
    experiment L s u r x = x + r • displacement L s u x := rfl

theorem displacement_apply (L : Matrix κ κ ℝ) (s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (x : κ × ι → ℝ) (b : κ) (i : ι) :
    displacement L s u x (b, i) =
      (L *ᵥ (orientation s • (fun c => u (replica x c) i))) b := by
  rw [displacement, broadcast_mulVec]
  rfl

theorem Dissipative.injective_experiment (hL : Dissipative L q) (h : FieldBound u s D)
    (hC : 3 + D ≤ q) (hs : s ∈ Ioo (0 : ℝ) 1) (hr : Step s r) :
    Function.Injective (experiment L s u r) :=
  hL.broadcast.injective_shift (h.stack.step hs hr) (by linarith)

theorem lipschitzWith_experiment [DecidableEq κ] (L : Matrix κ κ ℝ) (s r : ℝ) {B : ℝ≥0} (hu : LipschitzWith B u) :
    LipschitzWith (1 + ‖r • lin (broadcast ι L)‖₊ * B) (experiment L s u r) :=
  lipschitzWith_shift _ _ (lipschitzWith_oriented _ (lipschitzWith_stack hu))

theorem Dissipative.abs_displacement_le (hL : Dissipative L q) (hq : 1 ≤ q)
    {H : ℝ} (hb : ∀ x i, |u x i| ≤ H) (s : ℝ) (x : κ × ι → ℝ) (b : κ) (i : ι) :
    |displacement L s u x (b, i)| ≤ √(Fintype.card κ : ℝ) * H := by
  apply hL.abs_broadcast_apply_le hq
  intro c j
  rw [oriented, Pi.smul_apply, smul_eq_mul, abs_mul, abs_orientation, one_mul]
  exact hb _ _

theorem Dissipative.sum_sq_displacement_le (hL : Dissipative L q) (hq : 1 ≤ q)
    (s : ℝ) (u : (ι → ℝ) → ι → ℝ) (x : κ × ι → ℝ) :
    (∑ b, ∑ i, displacement L s u x (b, i) ^ 2) ≤ ∑ b, ∑ i, u (replica x b) i ^ 2 := by
  refine (hL.sum_sq_broadcast_le hq (oriented s (stack κ u) x)).trans_eq ?_
  simp only [oriented, Pi.smul_apply, smul_eq_mul, mul_pow, orientation_sq, one_mul, stack]

theorem Dissipative.sum_sq_displacement_sub_le (hL : Dissipative L q) (hq : 1 ≤ q)
    (hc : ∀ c : ℝ, L *ᵥ (fun _ => c) = 0) (s : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (x : κ × ι → ℝ) (b₀ : κ) :
    (∑ b, ∑ i, displacement L s u x (b, i) ^ 2) ≤
      ∑ b, ∑ i, (u (replica x b) i - u (replica x b₀) i) ^ 2 := by
  refine (hL.sum_sq_broadcast_sub_le hq hc (oriented s (stack κ u) x)
    (orientation s • u (replica x b₀))).trans_eq ?_
  simp only [oriented, Pi.smul_apply, smul_eq_mul, stack, ← mul_sub, mul_pow,
    orientation_sq, one_mul]

variable [DecidableEq κ]

theorem Dissipative.log_det_experiment (hL : Dissipative L q) (h : FieldBound u s D)
    (hC : 3 + D ≤ q) (hs : s ∈ Ioo (0 : ℝ) 1) (hr : Step s r)
    {x : κ × ι → ℝ} (hd : ∀ b, DifferentiableAt ℝ u (replica x b)) :
    let J := orientation s • block (fun b => jacobian u (replica x b))
    0 < (fderiv ℝ (experiment L s u r) x).det ∧
      |log (fderiv ℝ (experiment L s u r) x).det - r * trace (Linear.broadcast ι L * J)| ≤
        r ^ 2 * ∑ b, hsSq (jacobian u (replica x b)) := by
  have hd' := (hasFDerivAt_stack fun b => hasFDerivAt_jacobian (hd b)).differentiableAt
  have h' : DifferentiableAt ℝ (oriented s (stack κ u)) x :=
    (hd'.hasFDerivAt.const_smul (orientation s)).differentiableAt
  have h0 : 0 ≤ 2 + D := by linarith [h.nonneg]
  have he := hL.broadcast.log_det_shift (h.stack.step hs hr) h0 (by linarith) h'
  rw [jacobian_oriented s hd', jacobian_stack hd, hsSq_smul, orientation_sq, one_mul,
    hsSq_block] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
