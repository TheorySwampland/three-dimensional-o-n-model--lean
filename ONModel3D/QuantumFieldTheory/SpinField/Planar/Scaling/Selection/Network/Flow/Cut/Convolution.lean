module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite causal convolution of operator coefficients and its weighted estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A step of degree `j+1` uses the coefficient numbered `j`. -/
def past (H : ℕ → X →L[ℝ] Y) (w : ℕ → X) (n : ℕ) :=
  ∑ j ∈ Finset.range n, H j (w (n-1-j))

theorem past_zero (H : ℕ → X →L[ℝ] Y) (w : ℕ → X) : past H w 0 = 0 := by simp [past]

theorem past_succ (H : ℕ → X →L[ℝ] Y) (w : ℕ → X) (n : ℕ) :
    past H w (n+1) = H 0 (w n) + past (fun j => H (j+1)) w n := by
  rw [past,Finset.sum_range_succ',past,Nat.add_sub_cancel,Nat.sub_zero,add_comm]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [show n-(j+1) = n-1-j by omega]

theorem past_comp (L : Y →L[ℝ] Z) (H : ℕ → X →L[ℝ] Y) (w : ℕ → X) (n : ℕ) :
    past (fun j => L.comp (H j)) w n = L (past H w n) := by
  rw [past,past,map_sum]
  rfl

theorem past_sub (H K : ℕ → X →L[ℝ] Y) (w : ℕ → X) (n : ℕ) :
    past (H-K) w n = past H w n - past K w n := by
  simp only [past,Pi.sub_apply,_root_.sub_apply,Finset.sum_sub_distrib]

def cost (q : ℝ) (H : ℕ → X →L[ℝ] Y) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (q^(j+1))⁻¹ * ‖H j‖

theorem past_bound {H : ℕ → X →L[ℝ] Y} {q C : ℝ} (hq : 0 < q)
    {w : ℕ → X} {n : ℕ} (hw : ∀ i < n, ‖w i‖ ≤ C * q^i) :
    ‖past H w n‖ ≤ cost q H n * (C*q^n) := by
  rw [past,cost,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  refine ((H j).le_opNorm_of_le (hw _ (show n-1-j < n by omega))).trans_eq ?_
  have he : q^n = q^(j+1) * q^(n-1-j) := by rw [← pow_add,show j+1+(n-1-j) = n by omega]
  rw [he]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
