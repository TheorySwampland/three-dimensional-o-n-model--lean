module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Close
import Mathlib.Tactic.Positivity

/-! Count displacement factors before multiplying in the ring of moving
coefficients. At degree k at least d-k of d displacement factors have
to be evaluated at zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι} {w : ι → ℝ}
    {d e : ℕ} {p : Family ι E F} {q : Family ι E G}

def Order (l : Filter ι) (w : ι → ℝ) (d : ℕ) (p : Family ι E F) : Prop :=
  ∀ k : ℕ, (fun t => p t k) =O[l] fun t => w t ^ (d-k)

namespace Order

theorem zero (hp : BoundedCoeff l p) : Order l w 0 p := by
  intro k
  simpa only [Nat.zero_sub, pow_zero] using hp k

theorem one (hp : BoundedCoeff l p) (h₀ : (fun t => origin (p t)) =O[l] w) :
    Order l w 1 p := by
  intro k
  cases k with
  | zero =>
    simp only [Nat.sub_zero, pow_one]
    refine (IsBigO.of_norm_le fun t => ?_).trans h₀.norm_left
    exact (ContinuousMultilinearMap.curry0_norm (p t 0)).symm.le
  | succ k =>
    simpa only [Nat.sub_eq_zero_of_le (Nat.succ_pos k), pow_zero] using hp (k+1)

theorem linear (hp : Order l w d p) (L : F →L[ℝ] G) :
    Order l w d (fun t => L.compFormalMultilinearSeries (p t)) := by
  intro n
  refine (IsBigO.of_norm_le fun t => L.norm_compContinuousMultilinearMap_le (p t n)).trans ?_
  exact (hp n).norm_left.const_mul_left _

theorem product (hp : Order l w d p) (hq : Order l w e q) (hw : Tendsto w l (𝓝 0))
    (B : F →L[ℝ] G →L[ℝ] H) : Order l w (d+e) (Series.product B p q) := by
  intro n
  unfold Series.product
  refine IsBigO.fun_sum (A := fun i t => if hi : i ≤ n then
    block B (Nat.add_sub_of_le hi) (p t i) (q t (n-i)) else 0) ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [dite_eq_left hi']
  refine (IsBigO.of_norm_le (fun t => block_bound B (Nat.add_sub_of_le hi')
    (p t i) (q t (n-i)))).trans ?_
  have hb := ((hp i).norm_left.const_mul_left ‖B‖).mul (hq (n-i)).norm_left
  simp only [← pow_add] at hb
  refine hb.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [hw.norm.eventually_le_const (show ‖(0 : ℝ)‖ < 1 by simp)] with t ht
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) ht (by omega)

end Order
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
