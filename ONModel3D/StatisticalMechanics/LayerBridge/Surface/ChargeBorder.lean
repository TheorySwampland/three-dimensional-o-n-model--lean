module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Border
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Continuity
import Mathlib.Tactic.Positivity

/-! The uniform border error persists under integration against two independent
laws and averaging over all tile offsets, os/vector/surface.md, lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ}

theorem charge_border (k : Fin 3) (b L m : ℕ) (hL : radius b m + b ≤ L)
    (hβ : 0 ≤ β) (r : ℕ) (t : ℤ) {y : Site} (hy : y ∈ face k b)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    |charge k (face k L) hβ r t μ ν -
      (∑ x ∈ centers k b m, charge k (face k b) hβ r t
        (translate (y+x) μ) (translate (y+x) ν))| ≤
      12 * tileCost β r * (((face k L).card : ℝ) - (face k (radius b m)).card) +
      ((centers k b m).card : ℝ) * (4 * tileCost β r * rim k b) := by
  let G (B : Finset Site) := Function.uncurry (gap (N := N) k B hβ r t)
  have hi (B) : Integrable (G B) (μ.toMeasure.prod ν.toMeasure) :=
    (continuous_gap N k B hβ r t).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (B) : charge k B hβ r t μ ν = ∫ p, G B p ∂μ.toMeasure.prod ν.toMeasure :=
    (integral_prod _ (hi B)).symm
  simp_rw [← charge_move, he]
  rw [← integral_finsetSum _ (fun x _ => hi (move (y+x) (face k b))),
    ← integral_sub (hi _) (integrable_finsetSum _ fun x _ => hi (move (y+x) (face k b))),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C :=
    12 * tileCost β r * (((face k L).card : ℝ) - (face k (radius b m)).card) +
      ((centers k b m).card : ℝ) * (4 * tileCost β r * rim k b))
    (ae_of_all _ fun p => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    simpa only [G, Function.uncurry_def, gap_move] using
      gap_border k b L m hL hβ r t hy p.1 p.2
  · simp

private theorem abs_sub_average_le {D : Finset Site} (hd : 0 < (D.card : ℝ))
    {a E : ℝ} {F : Site → ℝ} (h : ∀ y ∈ D, |a - F y| ≤ E) :
    |a - (∑ y ∈ D, F y) / D.card| ≤ E := by
  have he : a - (∑ y ∈ D, F y) / D.card = (∑ y ∈ D, (a - F y)) / D.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hd.ne']
  rw [he, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem charge_tiling (k : Fin 3) (b L m : ℕ) (hL : radius b m + b ≤ L)
    (hβ : 0 ≤ β) (r : ℕ) (t : ℤ) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    |charge k (face k L) hβ r t μ ν -
      (∑ x ∈ face k (radius b m), charge k (face k b) hβ r t
        (translate x μ) (translate x ν)) / ((face k b).card : ℝ)| ≤
      12 * tileCost β r * (((face k L).card : ℝ) - (face k (radius b m)).card) +
      ((centers k b m).card : ℝ) * (4 * tileCost β r * rim k b) := by
  rw [← sum_centers k b m (fun x => charge k (face k b) hβ r t (translate x μ) (translate x ν))]
  exact abs_sub_average_le (by rw [face_card]; positivity)
    fun _ hy => charge_border k b L m hL hβ r t hy μ ν

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
