module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Prefix

/-! A uniformly bounded exterior expansion of the vacuum
provides the square integrable envelopes for all cell estimates. -/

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

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

open Split (actual norm_actual)

variable [Fintype J] (hh : 1 ≤ h) {U : J → Exterior h} {M ε : ℝ}

theorem near_of_blend (hM : 0 ≤ M) (hu : ∀ j, ‖(U j).val‖ ≤ M)
    (he : dist origin (b.blend U ((column S).reference hh)) ≤ ε) :
    b.Near hh M ε := by
  let v := (column S).reference hh
  let w := rim S hh v
  let a := (Lp.memLp w).norm.toLp _
  have ha : ⇑a =ᵐ[Split.law S] fun p => ‖w p‖ := MemLp.coeFn_toLp _
  have hn : ‖a‖ ≤ 1 := by
    refine (Lp.norm_le_norm_of_ae_le (g := w) ?_).trans ?_
    · filter_upwards [ha] with p hp
      rw [hp,norm_norm]
    rw [show w = rim S hh v from rfl,LinearIsometry.norm_map]
    exact ((actual hh (column S).project).le_of_opNorm_le
      (norm_actual hh (column S).project) origin).trans_eq (by rw [origin_norm,one_mul])
  refine ⟨rim S hh (b.blend U v),⟨M • a,?_,?_⟩,((rim S hh).dist_map ..).le.trans he⟩
  · rw [norm_smul,Real.norm_of_nonneg hM]
    exact mul_le_of_le_one_right hM hn
  filter_upwards [b.blend_rim U hh,Lp.coeFn_smul M a,ha,(column S).reference_ae hh]
    with p h₁ h₂ h₃ h₄
  refine ⟨fun j => (U j).val p.1 * (column S).amplitude hh p,fun j => ?_,h₁⟩
  change w p = _ at h₄
  rw [h₂,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hM,h₃,norm_norm,h₄,norm_smul,
    (column S).unit,mul_one,norm_mul]
  exact mul_le_mul_of_nonneg_right (((U j).val.norm_coe_le_norm p.1).trans (hu j)) (norm_nonneg _)

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
