module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clip

/-! Positive observed plane vectors have nonnegative core
representatives almost everywhere in the disintegration. -/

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

theorem scalar_light {A : Type} [MeasurableSpace A] {μ : Measure A} {z : Lp ℝ 2 μ} :
    Lp.posPart (-z) = 0 ↔ 0 ≤ᵐ[μ] ⇑z := by
  constructor
  · intro h
    have he := Lp.coeFn_posPart (-z)
    rw [h] at he
    filter_upwards [he,Lp.coeFn_neg z,Lp.coeFn_zero ℝ 2 μ] with a ha hb hc
    rw [hc,Pi.zero_apply,hb,Pi.neg_apply] at ha
    exact neg_nonpos.mp ((le_max_left ..).trans_eq ha.symm)
  intro h
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (-z),Lp.coeFn_neg z,Lp.coeFn_zero ℝ 2 μ,h]
    with a ha hb hc hd
  rw [ha,hb,hc,Pi.zero_apply,Pi.neg_apply,max_eq_right (neg_nonpos.mpr hd)]

theorem fiber_light (S : Mask h) (hh : 1 ≤ h) {x : State} (hx : Light x) :
    ∀ᵐ p ∂law S, 0 ≤ᵐ[prior (Core S)] ⇑(rim S hh x p) := by
  have hz : clip S (rim S hh (-x)) = 0 := by
    apply norm_eq_zero.mp
    rw [clip_norm,map_neg,scalar_light.mpr hx,norm_zero]
  have hh' := clip_ae S (rim S hh (-x))
  rw [hz,map_neg] at hh'
  filter_upwards [hh',Lp.coeFn_zero (Space S) 2 (law S),Lp.coeFn_neg (rim S hh x)]
    with p he hf hg
  rw [hf,Pi.zero_apply,hg,Pi.neg_apply] at he
  exact scalar_light.mp he.symm

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
