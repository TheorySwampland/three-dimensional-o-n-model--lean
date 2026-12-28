module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp

/-! Preservation of the cone on the Haar interior transfers to the
original magnetic plane for both vector slots. -/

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

namespace Split

open Cross.Plane (State)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {S : Mask h} {Y : Operator S}

def CorePositive (Y : Operator S) : Prop :=
  ∀ᵐ z ∂prior (Rim S), ∀ f g : Test (Core S), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    0 ≤ ⟪Y.op z (lift f),lift g⟫_ℝ

theorem CorePositive.trials (hy : CorePositive Y) (hh : 1 ≤ h) {F G : Observable}
    (hf : DependsOn F (plane 0)) (hg : DependsOn G (plane 0))
    (hf' : ∀ σ, 0 ≤ F σ) (hg' : ∀ σ, 0 ≤ G σ) :
    0 ≤ ⟪actual hh Y (trial h F),trial h G⟫_ℝ := by
  have hm : MeasurePreserving Prod.snd (law S) (prior (Rim S)) := measurePreserving_snd
  rw [← (rim S hh).inner_map_map,L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hm.quasiMeasurePreserving.ae hy,actual_ae hh Y (trial h F),
    profile_ae S F,profile_ae S G] with p hp ht hx hz
  rw [ht,identify S hh hf,identify S hh hg,hx,hz,map_smul,real_inner_smul_left,
    real_inner_smul_right,← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _)
    (hp (radial S F p) (radial S G p) (fun _ => hf' _) (fun _ => hg' _))

theorem CorePositive.apply (hy : CorePositive Y) (hh : 1 ≤ h) {x : State} (hx : Light x) :
    Light (actual hh Y x) := by
  refine light_of_trials (h := h) fun G hg hg' => ?_
  have hT : Light (adjoint (actual hh Y) (trial h G)) := by
    refine light_of_trials (h := h) fun F hf hf' => ?_
    rw [adjoint_inner_left,real_inner_comm]
    exact hy.trials hh hf hg hf' hg'
  rw [← adjoint_inner_right,← Cross.Plane.embed.inner_map_map]
  exact Cone.pair_nonneg hx hT

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
