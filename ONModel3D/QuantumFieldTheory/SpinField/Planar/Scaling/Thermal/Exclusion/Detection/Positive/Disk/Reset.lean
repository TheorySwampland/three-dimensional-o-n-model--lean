module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Projective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.FiberOrder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Conditional

/-! A one-sided conditional tail bound suffices for the projected
reference. This uses only the true square conditional law and the
norm-preserving magnetic disintegration. -/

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

open Split (Mask Base Core Rim rim clip clip_ae clip_norm light_origin fiber_light)

variable (S : Mask h)

theorem reset_mem (w : Split.Field S) :
    MemLp (fun p : Base S => ‖w p‖ • (column S).wave p.2) 2 (Split.law S) := by
  have hu : Continuous (fun p : Base S => (column S).wave p.2) :=
    lift.continuous.comp ((root S).continuous.comp continuous_snd)
  refine (Lp.memLp w).of_le ((Lp.memLp w).aestronglyMeasurable.norm.smul
    hu.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  rw [norm_smul,norm_norm,(column S).unit,mul_one]

/-- Replace the core by its actual marginal at fixed rim.
The amplitude of every exterior fiber is unchanged. -/
def reset (w : Split.Field S) : Split.Field S := (reset_mem S w).toLp _

theorem reset_ae (w : Split.Field S) :
    ⇑(reset S w) =ᵐ[Split.law S] fun p => ‖w p‖ • (column S).wave p.2 :=
  (reset_mem S w).coeFn_toLp

theorem reset_norm (w : Split.Field S) : ‖reset S w‖ = ‖w‖ := by
  refine Lp.norm_eq_norm_of_ae_eq ?_
  filter_upwards [reset_ae S w] with p h
  rw [h,norm_smul,norm_norm,(column S).unit,mul_one]

variable (hh : 1 ≤ h)

def tail (K : ℝ) : ℝ :=
  let w := rim S hh origin
  ‖clip S (w - K • reset S w)‖

theorem tail_bound {K : ℝ} (hk : 0 ≤ K) :
    ‖Lp.posPart (Cross.Plane.embed (origin - (2*K^2) • (column S).reference hh))‖ ≤
      2 * tail S hh K := by
  let w := rim S hh origin
  let v := rim S hh ((column S).reference hh)
  let c := 2*K^2
  have hm : MeasurePreserving Prod.snd (Split.law S) (prior (Rim S)) := measurePreserving_snd
  rw [← clip_norm S hh,map_sub,map_smul]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [clip_ae S (w - c • v),clip_ae S (w - K • reset S w),
    Lp.coeFn_sub w (c • v),Lp.coeFn_smul c v,Lp.coeFn_sub w (K • reset S w),
    Lp.coeFn_smul K (reset S w),reset_ae S w,(column S).reference_ae hh,
    fiber_light S hh light_origin,hm.quasiMeasurePreserving.ae (nonneg S)]
    with p ha hb h₁ h₂ h₃ h₄ hr hv hw hu
  change v p = _ at hv
  rw [ha,hb,h₁,h₃,Pi.sub_apply,Pi.sub_apply,h₂,h₄,Pi.smul_apply,Pi.smul_apply,hv,hr,
    smul_smul K _ _]
  exact projection_tail hk hw hu

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
