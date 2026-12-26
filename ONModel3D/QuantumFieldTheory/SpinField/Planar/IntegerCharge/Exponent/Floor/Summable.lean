module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Split the square of the site weight into three equal powers.
The maximum norm bounds each coordinate, so three shifted one-dimensional
series suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian

private theorem line {t : ℝ} (ht : t < -1) :
    Summable (fun i : ℤ => (1 + ‖i‖) ^ t) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr ht)
  apply Summable.of_nat_of_neg <;> simpa [Int.norm_eq_abs, add_comm] using hs

theorem square {p : ℝ} (hp : 3 / 2 < p) : Summable (fun x : Site => decay p x ^ 2) := by
  let t := -2 * p / 3
  have ht : t < -1 := by unfold t; linarith
  let f := fun i : ℤ => (1 + ‖i‖) ^ t
  have hn : 0 ≤ f := fun i => by change 0 ≤ (1 + ‖i‖) ^ t; positivity
  have hs : Summable f := line ht
  have hprod := hs.mul_of_nonneg (hs.mul_of_nonneg hs hn hn) hn
    (fun x => mul_nonneg (hn x.1) (hn x.2))
  have hi : Function.Injective (fun x : Site => (x 0, x 1, x 2)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
    (hprod.comp_injective hi)
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hle (i : Fin 3) : (1 + ‖x‖) ^ t ≤ f (x i) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right (norm_le_pi_norm x i) 1)
      (by linarith only [ht])
  calc
    _ = (1 + ‖x‖) ^ t * ((1 + ‖x‖) ^ t * (1 + ‖x‖) ^ t) := by
      rw [decay, sq, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      unfold t
      ring
    _ ≤ f (x 0) * (f (x 1) * f (x 2)) :=
      mul_le_mul (hle 0) (mul_le_mul (hle 1) (hle 2) (by positivity) (hn _))
        (by positivity) (hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
