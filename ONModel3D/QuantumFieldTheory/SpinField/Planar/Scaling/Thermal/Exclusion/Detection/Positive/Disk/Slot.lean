module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tested

/-! The two local cell insertions and the projected vacuum preserve
the magnetic order before taking a scaling limit. -/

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

namespace Split.Column

open InnerProductSpace (rankOne rankOne_apply)

variable {S : Mask h} {J : Type} {u : Column S} {c : Cells S J}

def Nonneg (u : Column S) : Prop :=
  ∀ᵐ z ∂prior (Rim S), ∀ᵐ x ∂prior (Core S), 0 ≤ u.wave z x

private theorem test_nonneg {x : Space S} (hx : ∀ᵐ σ ∂prior (Core S), 0 ≤ x σ)
    {f : Test (Core S)} (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ ⟪x,lift f⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hx,show ⇑(lift f) =ᵐ[prior (Core S)] f from ContinuousMap.coeFn_toLp _ _]
    with σ hσ ht
  rw [Real.inner_apply,ht]
  exact mul_nonneg hσ (hf _)

theorem place_positive (hu : Nonneg u) (hc : Nonnegative c) (j : J) :
    CorePositive (u.place c j) := by
  filter_upwards [hu,hc] with z hz hc
  intro f g hf hg
  change 0 ≤ ⟪rankOne ℝ ((c.bin z).cell j) (u.wave z) (lift f),lift g⟫_ℝ
  rw [rankOne_apply,real_inner_smul_left]
  exact mul_nonneg (test_nonneg hz hf) (test_nonneg (hc j) hg)

theorem project_positive (hu : Nonneg u) : CorePositive u.project := by
  filter_upwards [hu] with z hz
  intro f g hf hg
  change 0 ≤ ⟪rankOne ℝ (u.wave z) (u.wave z) (lift f),lift g⟫_ℝ
  rw [rankOne_apply,real_inner_smul_left]
  exact mul_nonneg (test_nonneg hz hf) (test_nonneg hz hg)

theorem weighted_positive (hu : Nonneg u) (hc : Nonnegative c) (Y : Operator S)
    (a : J × J) (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1) :
    CorePositive (u.weighted c Y a f hf hb) := by
  filter_upwards [place_positive hu hc a.1] with z hz
  intro p q h₁ h₂
  change 0 ≤ ⟪f (entry c Y a z) • (u.place c a.1).op z (lift p),lift q⟫_ℝ
  rw [real_inner_smul_left]
  exact mul_nonneg (hp _) (hz p q h₁ h₂)

theorem reference_light (hu : Nonneg u) (hh : 1 ≤ h) : Light (u.reference hh) :=
  (project_positive hu).apply hh light_origin

end Split.Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
