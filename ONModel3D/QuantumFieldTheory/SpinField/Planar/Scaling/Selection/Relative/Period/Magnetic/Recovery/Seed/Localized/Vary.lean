module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Lift
import Mathlib.Tactic.Linarith

/-! Joint convergence for changing inputs under products whose operator norms share a common bound. The product itself may vary with the positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset
open scoped Topology Classical

open UniqueCFT.Rigidity.Arc (Jet)
open Recovery.Local (multiply)
variable {n k : ℕ} {X Y I : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Module

variable {f : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y}
    {B : ℝ} {x : ℕ → Fin k → Values n X} {z : Fin k → Values n X}
    (h : ∀ i, ‖f i‖ ≤ B)

include h in
theorem vary (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => multiply n (f i) (x i) - multiply n (f i) z) atTop (𝓝 0) := by
  have hz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have he := (((hx.norm.max hz.norm).pow (Fintype.card (Fin k) - 1)).const_mul
    (toll n k * B * Fintype.card (Fin k))).mul (hx.sub hz).norm
  rw [sub_self,norm_zero,mul_zero] at he
  refine squeeze_zero_norm (fun i => ?_) he
  rw [← lift_apply,← lift_apply]
  refine ((lift n (f i)).norm_image_sub_le _ _).trans ?_
  have hf := (lift_bound n (f i)).trans (mul_le_mul_of_nonneg_left (h i) (toll_nonneg n k))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) (pow_nonneg
      (le_max_of_le_left (norm_nonneg _)) _)) (norm_nonneg _)

include h in
theorem vary_read (T : Values n (Y →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n))
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => L (pair T (multiply n (f i) (x i))) -
      L (pair T (multiply n (f i) z))) atTop (𝓝 0) := by
  have he := ((Recovery.probe T L).continuous.tendsto _).comp (vary h hx)
  simpa only [Function.comp_def,map_zero,map_sub,Recovery.probe_apply] using he

omit [NormedSpace ℝ X] in
theorem cons_limit {U : ℕ → Fin k → Values n X} {W : Fin k → Values n X}
    {v : ℕ → Values n X} {V : Values n X}
    (hv : Tendsto v atTop (𝓝 V)) (hu : Tendsto U atTop (𝓝 W)) :
    Tendsto (fun i => Fin.cons (v i) (U i) : ℕ → Fin (k+1) → Values n X)
      atTop (𝓝 (Fin.cons V W)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact hv
  | succ i => exact tendsto_pi_nhds.mp hu i

theorem scan_fade {f : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y}
    (h : ∀ i, ‖f i‖ ≤ B) (T : Values n (Y →L[ℝ] ℝ)) (L : Dual ℝ (Jet ℂ n))
    {U : ℕ → Fin k → Values n X} {W : Fin k → Values n X}
    {v : ℕ → Values n X} (hv : Tendsto v atTop (𝓝 0)) (hu : Tendsto U atTop (𝓝 W)) :
    Tendsto (fun i => scan (f i) T (U i) L (v i)) atTop (𝓝 0) := by
  have he := vary_read h T L (cons_limit hv hu)
  simp only [← scan_apply,map_zero,sub_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
