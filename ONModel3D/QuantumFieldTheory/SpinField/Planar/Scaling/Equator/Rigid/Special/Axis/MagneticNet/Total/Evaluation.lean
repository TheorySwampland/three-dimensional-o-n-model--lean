module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Tactic.Positivity

/-! The fourth moment of each component gives a continuous field
evaluation with values in L⁴. The two coordinates are assembled on
the same law, with no change of the measured representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory
open NonGaussian.Wick.Contact (continuous_component_moment)
open scoped ENNReal Topology

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {Q : FieldLaw 2} {M : MomentFamily 2}

theorem component_four (hm : RepresentsMoments Q M) (i : Fin 2) (f : RealTest) :
    MemLp (fun ω => ω (componentTest i f)) 4 Q.toMeasure := by
  have h : Integrable (fun ω => ω (componentTest i f)) Q.toMeasure := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] using
      (hm 1 (fun _ => i) (fun _ => f)).1
  apply (integrable_norm_rpow_iff h.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_ofNat,
    Real.norm_eq_abs,Real.rpow_ofNat,Even.pow_abs (show Even 4 by decide)] using
    (hm 4 (fun _ => i) (fun _ => f)).1

def componentEval (hm : RepresentsMoments Q M) (i : Fin 2) :
    RealTest →ₗ[ℝ] Lp ℝ 4 Q.toMeasure where
  toFun f := (component_four hm i f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun ω => ?_)
    simp only [componentTest,map_add,Pi.add_apply]
  map_smul' a f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun ω => ?_)
    simp only [componentTest,map_smul,Pi.smul_apply]

private theorem componentEval_norm (hm : RepresentsMoments Q M) (i : Fin 2) (f : RealTest) :
    ‖componentEval hm i f‖ =
      (mixedMoment Q (fun _ : Fin 4 => componentTest i f)) ^ ((4:ℝ)⁻¹) := by
  change ‖(component_four hm i f).toLp _‖ = _
  rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
    (component_four hm i f),ENNReal.toReal_ofReal (by positivity)]
  simp only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_ofNat,
    Real.norm_eq_abs,Real.rpow_ofNat,Even.pow_abs (show Even 4 by decide)]

def componentEvalL (hm : RepresentsMoments Q M) (i : Fin 2) :
    RealTest →L[ℝ] Lp ℝ 4 Q.toMeasure where
  toLinearMap := componentEval hm i
  cont := by
    have hc : Continuous fun f => ‖componentEval hm i f‖ := by
      simp_rw [componentEval_norm]
      exact (Real.continuous_rpow_const (q := (4:ℝ)⁻¹) (by positivity)).comp
        ((continuous_component_moment hm i 4).comp
          (continuous_pi (fun _ : Fin 4 => continuous_id)))
    refine continuous_of_continuousAt_zero (componentEval hm i) ?_
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [map_zero,norm_zero] using hc.tendsto 0

def evaluation (hm : RepresentsMoments Q M) : SpinTest 2 →L[ℝ] Lp ℝ 4 Q.toMeasure :=
  ∑ i : Fin 2, (componentEvalL hm i).comp (projectTest (N := 2) i)

theorem evaluation_ae (hm : RepresentsMoments Q M) (f : SpinTest 2) :
    ∀ᵐ ω ∂Q.toMeasure, evaluation hm f ω = ω f := by
  let g (i : Fin 2) := componentEvalL hm i (projectTest (N := 2) i f)
  have hg : ∀ᵐ ω ∂Q.toMeasure, ∀ i : Fin 2, g i ω =
      ω (componentTest i (projectTest (N := 2) i f)) :=
    ae_all_iff.mpr fun i => (component_four hm i _).coeFn_toLp
  filter_upwards [hg,Lp.coeFn_finsetSum Finset.univ g] with ω hω hs
  rw [evaluation,sum_apply]
  change (∑ i, g i) ω = ω f
  rw [hs,Finset.sum_apply]
  simp_rw [hω]
  rw [← map_sum]
  exact congrArg ω (sum_component_project f)

theorem evaluation_component (hm : RepresentsMoments Q M) (i : Fin 2) (f : RealTest) :
    evaluation hm (componentTest i f) = (component_four hm i f).toLp _ := by
  apply Lp.ext
  filter_upwards [evaluation_ae hm (componentTest i f),(component_four hm i f).coeFn_toLp]
    with ω hω h
  exact hω.trans h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
