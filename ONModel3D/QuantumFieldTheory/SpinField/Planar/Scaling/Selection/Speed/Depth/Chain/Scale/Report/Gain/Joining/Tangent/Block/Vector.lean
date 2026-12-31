module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Entry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite feature vectors use the supremum norm. Choose the
per-coordinate allowance before taking the block width large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {I : Type} [Fintype I] {μ : FieldLaw 2}
    {X Y Z : Field 2 → I → ℝ} {D E lo y τ : ℝ}

def Bound (μ : FieldLaw 2) (X : Field 2 → I → ℝ) (D : ℝ) : Prop :=
  Integrable (fun ω => ‖X ω‖^2) μ.toMeasure ∧ (∫ ω, ‖X ω‖^2 ∂μ.toMeasure) ≤ D

private theorem dominate (x : I → ℝ) : ‖x‖^2 ≤ ∑ i, (x i)^2 := by
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (x j))
  refine (Real.le_sqrt (norm_nonneg _) hp).mp ?_
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  apply (Real.le_sqrt (norm_nonneg _) hp).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun k => (x k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem vector (h : ∀ d, Square μ (fun ω => X ω d) E)
    (he : Fintype.card I * E ≤ D) : Bound μ X D := by
  have hi (d : I) (_ : d ∈ Finset.univ) := (h d).2.1
  have hm : Measurable X := Measurable.of_eval fun d => (h d).1
  have ht := integrable_finsetSum _ hi
  have hx : Integrable (fun ω => ‖X ω‖^2) μ.toMeasure := by
    refine ht.mono' (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact dominate _
  refine ⟨hx,(integral_mono hx ht fun ω => dominate _).trans ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_card_nsmul _ _ E (fun i _ => (h i).2.2)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  exact he

theorem align (hlo : 0 < lo) (hy : lo ≤ y) (hm : Measurable Y) (hz : Measurable Z)
    (hY : Bound μ (fun ω => Y ω - y • X ω) (lo^2 * (τ/4)))
    (hZ : Bound μ (fun ω => X ω - Z ω) (τ/4)) :
    Bound μ (fun ω => y⁻¹ • Y ω - Z ω) (τ) := by
  have hy' := hlo.trans_le hy
  have hp (ω : Field 2) : ‖y⁻¹ • Y ω - Z ω‖^2 ≤
      (2 / lo^2) * ‖Y ω - y • X ω‖^2 + 2 * ‖X ω - Z ω‖^2 := by
    have hh := norm_add_le (y⁻¹ • (Y ω - y • X ω)) (X ω - Z ω)
    rw [smul_sub,inv_smul_smul₀ hy'.ne',sub_add_sub_cancel] at hh
    have he : ‖y⁻¹ • Y ω - X ω‖ ≤ lo⁻¹ * ‖Y ω - y • X ω‖ := by
      rw [← show y⁻¹ • (Y ω - y • X ω) = y⁻¹ • Y ω - X ω by
        rw [smul_sub,inv_smul_smul₀ hy'.ne'],norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hlo hy) (norm_nonneg _)
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hh.trans (add_le_add_left he _)) 2
    rw [div_eq_mul_inv,← inv_pow]
    linarith only [ha,sq_nonneg (lo⁻¹ * ‖Y ω - y • X ω‖ - ‖X ω - Z ω‖)]
  have ht := (hY.1.const_mul (2 / lo^2)).add (hZ.1.const_mul 2)
  have hi : Integrable (fun ω => ‖y⁻¹ • Y ω - Z ω‖^2) μ.toMeasure := by
    refine ht.mono' ((((hm.const_smul y⁻¹).sub hz).norm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp _
  refine ⟨hi,(integral_mono hi ht hp).trans ?_⟩
  rw [integral_add' (hY.1.const_mul _) (hZ.1.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hY.2 (by positivity))
    (mul_le_mul_of_nonneg_left hZ.2 zero_le_two)).trans_eq ?_
  field_simp
  ring

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
