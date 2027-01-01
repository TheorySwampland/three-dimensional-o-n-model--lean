module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Amount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price the whole binary subdivision with a common power.
The terminal contribution is kept separate since its scale is the
length of a final interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Finset Real Set

variable {D h σ : ℝ} {F : Readout} {k : ℕ}

theorem assemble {f : ℕ → Bow.Field} {c : ℕ → ℝ}
    (hs : ∀ j < k, Bounds (c j) (f j)) :
    Bounds (∑ j ∈ range k, c j) (fun z => ∑ j ∈ range k, f j z) := by
  induction k with
  | zero =>
    simp only [range_zero,sum_empty]
    exact Bounds.zero _ (fun _ _ => rfl)
  | succ k ih =>
    have h := (ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))).add (hs k (Nat.lt_succ_self _))
    rw [sum_range_succ]
    exact h.congr fun _ _ => sum_range_succ _ _

theorem hinges (hd : 0 < D) (hh : 0 < h) (hs : 0 < σ)
    (hc : ∀ j < k, Bounds (cost D h σ j) (hinge F h j)) :
    Bounds (D / factor σ * h^(1+σ)) (total F h k) :=
  (assemble (f := fun j z => 2^j * hinge F h j z) (c := amount D h σ)
    (fun j hj => (hc j hj).scale (by positivity))).weaken (sum_bound hd hh hs k)

def constant (D σ : ℝ) := 34 * (D / factor σ) + 3*D

theorem constant_pos (hd : 0 < D) (hs : 0 < σ) : 0 < constant D σ := by
  have hf := factor_pos hs
  unfold constant
  positivity

theorem price_le (hd : 0 < D) (hh : 0 < h) (hs : 0 < σ) {A : ℝ}
    (ha : 2^k*A ≤ D*h^(1+σ)) :
    price (fun j => 4*(8*cost D h σ j)+cost D h σ j) k (A+A+cost D h σ k)
      + D / factor σ * h^(1+σ) ≤ constant D σ * h^(1+σ) := by
  have he (j : ℕ) : 2^j*(4*(8*cost D h σ j)+cost D h σ j) = 33*amount D h σ j := by
    unfold amount
    ring
  simp only [price,he,← Finset.mul_sum,constant]
  have hb := amount_bound hd hh hs k
  unfold amount at hb
  linarith only [ha,hb,sum_bound hd hh hs k]

theorem lift {D' σ' : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
    (hd : 0 < D') (hD : D' ≤ D) (he : σ ≤ σ') (j : ℕ) :
    cost D' h σ' j ≤ cost D h σ j := by
  have hp : 0 < h/(2:ℝ)^j := div_pos hh.1 (by positivity)
  have hu := (div_le_self hh.1.le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num))).trans hh.2
  exact mul_le_mul hD (rpow_le_rpow_of_exponent_ge hp hu (by linarith only [he] :
    1+σ ≤ 1+σ')) (by positivity) (hd.le.trans hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
