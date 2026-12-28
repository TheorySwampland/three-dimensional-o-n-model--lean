module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Residual

/-! A norm comparison for three pointwise contributions in
the true magnetic plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Positive.Cross (Space)

def magnitude (x : Space) : Space := (Lp.memLp x).norm.toLp _

theorem magnitude_ae (x : Space) :
    ⇑(magnitude x) =ᵐ[vacuum] fun σ => ‖x σ‖ :=
  MemLp.coeFn_toLp _

theorem magnitude_norm (x : Space) : ‖magnitude x‖ = ‖x‖ := by
  refine Lp.norm_eq_norm_of_ae_eq ?_
  filter_upwards [magnitude_ae x] with σ he
  rw [he,norm_norm]

theorem majorant {f x y z : Space} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ᵐ σ ∂vacuum, |f σ| ≤ |x σ| + a * |y σ| + b * |z σ|) :
    ‖f‖ ≤ ‖x‖ + a * ‖y‖ + b * ‖z‖ := by
  let u := magnitude x
  let v := a • magnitude y
  let w := b • magnitude z
  have h : ‖f‖ ≤ ‖u + v + w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [he,Lp.coeFn_add (u+v) w,Lp.coeFn_add u v,Lp.coeFn_smul a (magnitude y),
      Lp.coeFn_smul b (magnitude z),magnitude_ae x,magnitude_ae y,magnitude_ae z]
      with σ h₀ h₁ h₂ h₃ h₄ hx hy hz
    rw [h₁,Pi.add_apply,h₂,Pi.add_apply]
    unfold u v w
    rw [h₃,h₄,Pi.smul_apply,Pi.smul_apply,hx,hy,hz,smul_eq_mul,smul_eq_mul]
    simp only [Real.norm_eq_abs]
    exact h₀.trans (le_abs_self _)
  refine h.trans ((norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans_eq ?_))
  unfold u v w
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
    magnitude_norm,magnitude_norm,magnitude_norm]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
