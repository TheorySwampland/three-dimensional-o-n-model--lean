module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Density

/-! The pointwise normal bound in the spherical area normalization.
It is uniform in the preceding height and requires no independence
between different observation points of the same wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open MeasureTheory Wave Set
open Angle (Direction area)
open scoped ENNReal

def normalCost : ℝ := (raw.real cube)⁻¹ * cost

theorem normalCost_pos : 0 < normalCost :=
  mul_pos (inv_pos.mpr (ENNReal.toReal_pos raw_cube_pos.ne' raw_cube_finite)) cost_pos

def advance (θ d : ℝ) (x : Space) (V : Table) : Space :=
  x + (θ*d) • WithLp.toLp 2 (fun i => ∑ j, V i j)

theorem continuous_advance (θ d : ℝ) (x : Space) : Continuous (advance θ d x) := by
  let P : Table →ₗ[ℝ] Space :=
    { toFun := fun V => WithLp.toLp 2 (fun i => ∑ j, V i j)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  exact continuous_const.add (P.continuous_of_finiteDimensional.const_smul (θ*d))

variable {F : Space → ℝ} {θ d : ℝ}

theorem advance_eq {q : Pair} (hq : q ∈ cube) (θ d : ℝ) (x : Space) :
    phi (coeff q) θ d x = advance θ d x (rotate (d⁻¹ • x) q).1 := by
  simp only [phi,field,advance,coeff_value hq]

theorem derivative (hF : Differentiable ℝ F) (θ : ℝ) (hd : 0 < d)
    (x : Space) (c : Coeff) :
    fderiv ℝ (F ∘ phi c θ d) x =
      tilt (fderiv ℝ F (phi c θ d x)) θ (slopes c (d⁻¹ • x)) := by
  rw [fderiv_comp _ (hF _) (differentiable_phi _ _ hd _),fderiv_phi _ _ hd,fderiv_field]
  rfl

theorem continuous_derivative (hF : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F))
    (θ : ℝ) (hd : 0 < d) (x : Space) :
    Continuous fun c => fderiv ℝ (F ∘ phi c θ d) x := by
  simp only [derivative hF θ hd]
  refine continuous_tilt (hc.comp ((continuous_phi θ d).comp
    (continuous_id.prodMk continuous_const))) ?_ _
  unfold slopes Wave.slope
  fun_prop

theorem density (hF : Differentiable ℝ F) (hc : Continuous (fderiv ℝ F))
    (hp : ∀ z, 0 < ‖fderiv ℝ F z‖) (hθ : 0 < θ) (ht : 12*θ ≤ 1/2)
    (hd : 0 < d) (x : Space) (S : Set Direction) (hS : MeasurableSet S) :
    law ((fun c => direction (fderiv ℝ (F ∘ phi c θ d) x)) ⁻¹' S) ≤
      ENNReal.ofReal (normalCost/θ^2) * area S := by
  let G := fun V => fderiv ℝ F (advance θ d x V)
  have hg : Continuous G := hc.comp (continuous_advance θ d x)
  have h := joint_density hg (fun V => hp _) hθ ht hS
  rw [law_apply (hS.preimage (measurable_direction (continuous_derivative hF hc θ hd x))),
    ← rotate_image (d⁻¹ • x) (cube ∩ _),normalCost,mul_div_assoc,
    ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
    ENNReal.ofReal_inv_of_pos (show 0 < raw.real cube from
      ENNReal.toReal_pos raw_cube_pos.ne' raw_cube_finite),
    ofReal_measureReal raw_cube_finite,mul_assoc]
  refine mul_le_mul_right ((measure_mono ?_).trans h) _
  rintro _ ⟨q,⟨hq,hq'⟩,rfl⟩
  refine ⟨rotate_bound _ hq,?_⟩
  rw [mem_preimage,mem_preimage,derivative hF θ hd,advance_eq hq,coeff_slopes hq] at hq'
  exact hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
