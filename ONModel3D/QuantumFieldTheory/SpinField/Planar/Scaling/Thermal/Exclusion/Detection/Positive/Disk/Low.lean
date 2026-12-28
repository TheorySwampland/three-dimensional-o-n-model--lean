module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Unit

/-! A lower-tail estimate in the true angular law gives a
uniform comparison with the vacuum against nonnegative vectors. -/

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

open Cross.Plane (State value agrees measured)
open Positive.Cross (Space)
open Disk.Cone (part part_ae part_norm pair_nonneg)
open CenterPlane (observed_le)
open Split (Light)

def low (v : State) (δ : ℝ) := {σ | value v σ < δ}

theorem low_measurable (v : State) (δ : ℝ) : MeasurableSet (low v δ) :=
  measurableSet_lt ((measured v).mono (observed_le _ _) le_rfl) measurable_const

theorem part_mass {s : Set (SpinConfiguration 2)} (hs : MeasurableSet s) :
    ‖part hs (Cross.Plane.embed origin)‖^2 = vacuum.real s := by
  rw [part_norm,Domination.mass]
  refine Eq.trans (integral_congr_ae (g := fun _ => (1:ℝ)) ?_) ?_
  · filter_upwards [ae_restrict_of_ae constant] with σ hσ
    simp [hσ]
  simp [Measure.real]

theorem low_estimate {δ ε : ℝ} (hd : 0 < δ) (he : 0 ≤ ε) {v : State} (hv : Light v)
    (hm : vacuum.real (low v δ) ≤ ε^2) {z : Space} (hz : 0 ≤ᵐ[vacuum] ⇑z) :
    ⟪z,Cross.Plane.embed origin⟫_ℝ ≤ ‖z‖ * ε + δ⁻¹ * ⟪z,Cross.Plane.embed v⟫_ℝ := by
  let a := Cross.Plane.embed origin
  let b := Cross.Plane.embed v
  let w := part (low_measurable v δ) a
  have hw : ‖w‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) he).mp ((part_mass (low_measurable v δ)).le.trans hm)
  have hx : 0 ≤ᵐ[vacuum] ⇑(w + δ⁻¹ • b - a) := by
    filter_upwards [Lp.coeFn_sub (w + δ⁻¹ • b) a,Lp.coeFn_add w (δ⁻¹ • b),
      Lp.coeFn_smul δ⁻¹ b,part_ae (low_measurable v δ) a,constant,agrees v,hv]
      with σ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change w σ = _ at h₄
    change a σ = 1 at h₅
    change b σ = value v σ at h₆
    change (0:ℝ) ≤ b σ at h₇
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul,h₄,h₅,Pi.zero_apply]
    by_cases hσ : σ ∈ low v δ
    · rw [Set.indicator_of_mem hσ,h₅,add_sub_cancel_left]
      exact mul_nonneg (inv_nonneg.mpr hd.le) h₇
    rw [Set.indicator_of_notMem hσ,zero_add,sub_nonneg,h₆,← div_eq_inv_mul,one_le_div hd]
    exact le_of_not_gt hσ
  have ht := pair_nonneg hz hx
  rw [inner_sub_right,sub_nonneg,inner_add_right,real_inner_smul_right] at ht
  exact ht.trans (add_le_add (((le_abs_self _).trans (abs_real_inner_le_norm ..)).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) le_rfl)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
