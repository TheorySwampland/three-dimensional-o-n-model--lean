module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Close

/-! The sum of the per-increment logarithmic errors is controlled by
the elapsed time and the square of the prescribed terminal count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

def row (c : Side E × Fin m → ℝ) (n : Flow (Side E)) (i : Side E) :=
  ∏ j : Fin m, Bessel.I (c (i,j)) (Arrow.net n i).natAbs / Bessel.I (c (i,j)) 0

theorem row_nonneg (hc : 0 ≤ c) (n : Flow (Side E)) (i : Side E) :
    0 ≤ row c n i :=
  prod_nonneg fun _ _ => div_nonneg (Bessel.I_nonneg (hc _) _) (Bessel.I_nonneg (hc _) _)

theorem Close.row_le (h : Close Δ d i k k' c c') (n : Flow (Side E)) :
    row c n i ≤ Real.exp (192*(Arrow.total n i : ℝ)^2*d) * row c' n i := by
  let j := (Arrow.net n i).natAbs
  have hd := h.distance
  have hp := h.step
  have he : (m:ℝ) * (192*(j:ℝ)^2*Δ*d) ≤ 192*(Arrow.total n i : ℝ)^2*d := by
    calc
      _ = 192*(j:ℝ)^2*d * ((m:ℝ)*Δ) := by ring
      _ ≤ 192*(j:ℝ)^2*d := mul_le_of_le_one_right (by positivity) h.length
      _ ≤ _ := by gcongr; exact Nat.cast_le (α := ℝ) |>.mp (Net.order_le_total n i)
  have hr (l : Fin m) := ratio_bound h.step (h.lower l) (h.lower' l) (h.near l) j
  refine (prod_le_prod₀ (fun l _ => div_nonneg (Bessel.I_nonneg (h.hc _) _)
    (Bessel.I_nonneg (h.hc _) _)) (fun l _ => hr l)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (row_nonneg h.hc' n i)

variable [Fintype E]

theorem normal_eq (u v : E → V) (k : Side E → ℝ) (c : Side E × Fin m → ℝ)
    (t : E → ℝ) (n : Flow (Side E)) :
    Chain.normal u v k c t n = Chain.base u v k t n * ∏ l, row c n l := by
  rw [Chain.normal, Fintype.prod_prod_type]
  rfl

theorem Close.rows_le (h : Close Δ d i k k' c c') (n : Flow (Side E)) :
    (∏ l, row c n l) ≤ Real.exp (192*(Arrow.total n i : ℝ)^2*d) * ∏ l, row c' n l := by
  have he : (∏ l ∈ univ.erase i, row c n l) = ∏ l ∈ univ.erase i, row c' n l := by
    refine prod_congr rfl fun l hl => ?_
    simp only [row, h.sameRate l (mem_erase.mp hl).1]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (row c' n) (mem_univ i), he,
    mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (h.row_le n) (prod_nonneg fun l _ => row_nonneg h.hc' n l)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
