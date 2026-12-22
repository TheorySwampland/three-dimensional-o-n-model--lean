module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Error
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Restore

/-! The background for a fixed local neutral charge. The same
unnormalized insertion supplies both entries of the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter StatisticalMechanics.PhaseDiagram XY Arm
open scoped Topology

local notation "μ" => XY.freeState betaChi
local notation "G" => twoPoint μ

variable (L : Finset LatticeBond) (p : Charge Site)

def kernel (x y : Site) : ℝ :=
  weakened μ L (p * (evaluation x / evaluation y)) / weakened μ L p

def finiteKernel (n : ℕ) (x y : Site) : ℝ :=
  partialMoment L n (p * (evaluation x / evaluation y)) / partialMoment L n p

private theorem finiteKernel_eq (n : ℕ) :
    (fun x y : ↥(region L n) => finiteKernel L p n x.val y.val) =
      Switch.background (volume L n) (coupling L n) (relabel (projection L n) p) := by
  funext x y
  have h (z : ↥(region L n)) : projection L n z.val = z :=
    Subtype.ext (proj_mem L n z.property)
  rw [finiteKernel,partialMoment,partialMoment,Switch.background,XY.fourier,XY.fourier,
    div_div_div_cancel_right₀ (partition_pos _ _ _).ne',
    div_div_div_cancel_right₀ (partition_pos _ _ _).ne',map_mul,map_div,
    relabel_evaluation,relabel_evaluation,h x,h y,mul_div_assoc]

theorem sharp_kernel (hp : 0 < weakened μ L p) (b : Site) :
    Sharp G (kernel L p) 0 b := by
  refine sharp_limit (eventually_region L) (L := finiteKernel L p)
    (fun x y => (tendsto_partial L _).div (tendsto_partial L p) hp.ne') 0 b ?_
  filter_upwards [(tendsto_partial L p).eventually (lt_mem_nhds hp)] with n hn h₀ hb
  have hc : 0 < coefficient (volume L n).charge (coupling L n) (relabel (projection L n) p) :=
    (div_pos_iff_of_pos_right (partition_pos _ _ _)).mp hn
  rw [finiteKernel_eq]
  exact sharp_finite _ (coupling_nonneg L n) _ (div_pos hc (partition_pos _ _ _)) _ _ _

theorem localized_kernel (u : Counts L) : Localized G (kernel L (sector L u)) := by
  have hp := sector_pos L u
  obtain ⟨B,hB,he⟩ := weakened_cluster Threshold.free_at_chi L
  refine ⟨fun x y => div_nonneg (weakened_nonneg L _) hp.le,sharp_kernel L _ hp,?_⟩
  refine ⟨B * major u / weakened μ L (sector L u),
    div_nonneg (mul_nonneg hB (major_pos u).le) hp.le,fun x y => ?_⟩
  rw [kernel,div_sub' hp.ne',abs_div,abs_of_pos hp,
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (he u x y) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
