module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading

/-! Use the actual two expenditures from the finite free graph.
The paired mark remains in the prescribed band after converting
the real lower bounds to nonnegative integral weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open NonGaussian Bridge
open scoped ENNReal Classical

variable {N : ℕ} {x : Site} {r S m : ℝ}

/-- The second site belongs to the same band and is separated
from the first by at least one inner radius. -/
def partners (x : Site) (r S : ℝ) (a : Cell N) :=
  (band (N := N) x r S).filter fun b => r ≤ dist a.val b.val

theorem amount {q p s : Cell N → ℝ} (hs : s ≤ p) (hp : p ≤ q)
    (hm : 0 ≤ m) (h : separated x r S m q p s) :
    Amount (band x r S) (partners x r S) (ENNReal.ofReal m) q p s := by
  have hf (i : Cell N) : 0 ≤ q i - p i := sub_nonneg.mpr (hp i)
  have hg (i : Cell N) : 0 ≤ p i - s i := sub_nonneg.mpr (hs i)
  constructor
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
    exact ENNReal.ofReal_le_ofReal h.1
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i)]
    exact ENNReal.ofReal_le_ofReal h.2.1
  rw [← ENNReal.ofReal_pow hm]
  refine (ENNReal.ofReal_le_ofReal h.2.2).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun b _ => mul_nonneg (hf i) (hg b)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hf i) (hg b))]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_mul (hf i)

theorem separated_le {E : Type} [Fintype E] (g : Bridge.Graph (Cell N) E)
    (D H : Cell N → Prop) (a b : Cell N) (u v : Cell N × Cell N) (hm : 0 < m) :
    backward g D H (separated x r S m) a b u v ≤
      cost g D a b u v (band x r S) (partners x r S) (ENNReal.ofReal m) :=
  restore g D a b u v H (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top
    fun _ _ _ hs hp h => amount hs hp hm.le h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
