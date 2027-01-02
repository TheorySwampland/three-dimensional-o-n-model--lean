module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Compose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound a scalar replacement on the unit ball using the finite coefficient recovery operators and all ordered compositions of the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter Module WordJet PowerSeries
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X} {n : ℕ} {E : ℝ}
    (b : Basis I ℝ X) (T : FormalMultilinearSeries ℝ X X)

def compositionPrice (n : ℕ) : ℝ :=
  ∑ c : Composition n, ‖(Arm.sample X c.length).restore‖ * ∏ i, ‖T (c.blocksFun i)‖

theorem composition_nonneg (n : ℕ) : 0 ≤ compositionPrice T n := by
  unfold compositionPrice
  exact sum_nonneg fun c _ => mul_nonneg (norm_nonneg (Arm.sample X c.length).restore)
    (prod_nonneg fun i _ => norm_nonneg (T (c.blocksFun i)))

omit [FiniteDimensional ℝ X] in
theorem unit_input {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X [×n]→L[ℝ] F) (hx : ‖x‖ ≤ 1) : ‖L (fun _ => x)‖ ≤ ‖L‖ := by
  refine (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) hx

theorem replace_bound (hE : 0 ≤ E) {f : X → Direction}
    (hf : ∀ i ≤ n, ∀ z, ‖z‖ ≤ 1 → |coeff i (f z)| ≤ E) (hx : ‖x‖ ≤ 1) :
    |coeff n (replace T f x)| ≤ compositionPrice T n * E := by
  rw [replace,Profile.ray,coeff_mk,← Real.norm_eq_abs]
  refine (unit_input _ hx).trans ?_
  rw [FormalMultilinearSeries.comp,compositionPrice,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  refine ((Arm.represent f).compAlongComposition_norm T c).trans ?_
  rw [mul_right_comm _ (∏ i, ‖T (c.blocksFun i)‖)]
  exact mul_le_mul_of_nonneg_right (Arm.represent_bound hE (hf _ c.length_le))
    (prod_nonneg fun _ _ => norm_nonneg _)

theorem replace_sub (f g : X → Direction) (x : X) :
    replace T (f-g) x = replace T f x - replace T g x := by
  ext j
  simp only [replace,Profile.ray,map_sub,coeff_mk,FormalMultilinearSeries.comp,
    _root_.sum_apply,FormalMultilinearSeries.compAlongComposition_apply,
    Arm.represent_sub,_root_.sub_apply,sum_sub_distrib]

def rightPrice (i : I) (n : ℕ) : ℝ :=
  ‖(b.coord i).toContinuousLinearMap‖ * ‖T.derivSeries n‖

omit [Fintype I] in
theorem right_bound (i : I) (n : ℕ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |coeff n (Profile.ray (component b T i y) x)| ≤ rightPrice b T i n := by
  rw [component_coeff,← Real.norm_eq_abs]
  let L := (b.coord i).toContinuousLinearMap
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine ((T.derivSeries n (fun _ => x)).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans (unit_input _ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
