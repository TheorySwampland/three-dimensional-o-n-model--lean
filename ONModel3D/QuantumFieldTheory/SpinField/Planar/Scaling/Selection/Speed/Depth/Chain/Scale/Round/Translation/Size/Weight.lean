module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical
open Stress.Fixed.Construction.Mesh

/-- Translating a test grows its scalar size by at most the fourth power
of one plus the displacement. -/
theorem shifted_size (i : Site) (f : RealTest) :
    testSize (Seed.shifted i f) ≤ 2^4 * (1+‖i‖)^4 * testSize f := by
  have hi : ‖Root.embed i‖ = ‖i‖ := Grid.norm_embed i
  have h₀ : 0 ≤ 2^4 * (1+‖i‖)^4 * testSize f :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  apply Observation.Estimate.Tail.size_bound h₀
  intro u
  let v := u - Root.embed i
  have hshift : Seed.shifted i f u = f v := by
    rw [Seed.shifted, SchwartzMap.compSubConstCLM_apply]
    rfl
  rw [hshift]
  have htri : ‖u‖ ≤ ‖v‖ + ‖i‖ := by
    rw [← hi]
    exact norm_le_norm_sub_add u (Root.embed i)
  have hb : 1+‖u‖ ≤ (1+‖i‖)*(1+‖v‖) := by
    nlinarith only [htri, mul_nonneg (norm_nonneg i) (norm_nonneg v)]
  have hv : (1+‖v‖)^4 * ‖f v‖ ≤ 2^4 * testSize f := by
    simpa only [norm_iteratedFDeriv_zero, testSize] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl f v
  calc
    _ ≤ ((1+‖i‖)*(1+‖v‖))^4 * ‖f v‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (norm_nonneg _)
    _ = (1+‖i‖)^4 * ((1+‖v‖)^4 * ‖f v‖) := by rw [mul_pow, mul_assoc]
    _ ≤ (1+‖i‖)^4 * (2^4 * testSize f) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
