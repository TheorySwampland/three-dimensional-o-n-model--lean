module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Graph
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! Differentiability on the three axes gives differentiability of
the product orbit at the identity. The group acts strongly, so we
first telescope the increments and then take their joint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

namespace Relations

private def tangent (u v w : H) : Parameter →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight u +
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight v +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight w

private theorem increment (W : ℝ → Motion H) (hw : W 0 = 1) (t : ℝ) :
    t • dslope (fun r => W r x) 0 t = W t x - x := by
  simpa only [sub_zero,hw] using!
    sub_smul_dslope (fun r => W r x) 0 t

variable (h : Relations U V l)
include h

theorem differentiable (hu : DifferentiableAt ℝ (fun t => U t x) 0)
    (hd : DifferentiableAt ℝ (fun t => l t x) 0)
    (hk : DifferentiableAt ℝ (fun t => opposite U V t x) 0) :
    DifferentiableAt ℝ (path U V l x) 0 := by
  let u (g : Parameter) := dslope (fun t => U t x) 0 g.1
  let v (g : Parameter) := h.motion.value (g.1,0,0) (dslope (fun t => l t x) 0 g.2.1)
  let w (g : Parameter) := h.motion.value (g.1,g.2.1,0)
    (dslope (fun t => opposite U V t x) 0 g.2.2)
  let A (g : Parameter) := tangent (u g) (v g) (w g)
  have h₁ : ContinuousAt u 0 :=
    (continuousAt_dslope_same.mpr hu).comp (f := Prod.fst) continuous_fst.continuousAt
  have h₂ : ContinuousAt v 0 := h.forward.continuousAt.comp
    (f := fun g : Parameter => ((g.1,0,0),dslope (fun t => l t x) 0 g.2.1))
    ((show ContinuousAt (fun g : Parameter => (g.1,(0:ℝ),(0:ℝ))) 0 by fun_prop).prodMk
      ((continuousAt_dslope_same.mpr hd).comp (f := fun g : Parameter => g.2.1)
        (continuous_fst.comp continuous_snd).continuousAt))
  have h₃ : ContinuousAt w 0 := h.forward.continuousAt.comp
    (f := fun g : Parameter => ((g.1,g.2.1,0),dslope (fun t => opposite U V t x) 0 g.2.2))
    ((show ContinuousAt (fun g : Parameter => (g.1,g.2.1,(0:ℝ))) 0 by fun_prop).prodMk
      ((continuousAt_dslope_same.mpr hk).comp (f := fun g : Parameter => g.2.2)
        (continuous_snd.comp continuous_snd).continuousAt))
  have hc : ContinuousAt A 0 := by
    refine continuousAt_clm_apply.mpr fun g => ?_
    change ContinuousAt (fun z => g.1 • u z + g.2.1 • v z + g.2.2 • w z) 0
    exact ((continuousAt_const.smul h₁).add (continuousAt_const.smul h₂)).add
      (continuousAt_const.smul h₃)
  have he (g : Parameter) : path U V l x g - path U V l x 0 = A g g := by
    rw [path_eq (x := x) 0,h.identity]
    change _ - x = g.1 • u g + g.2.1 • v g + g.2.2 • w g
    unfold u v w
    rw [increment U h.group.zero,← ContinuousLinearMap.map_smul_of_tower,
      increment l l.zero,← ContinuousLinearMap.map_smul_of_tower,
      increment _ h.other.zero,map_sub,map_sub]
    have e₁ (z : H) : h.motion.value (g.1,0,0) z = U g.1 z :=
      DFunLike.congr_fun (h.axis_time _) z
    have e₂ (z : H) : h.motion.value (g.1,g.2.1,0) z = U g.1 (l g.2.1 z) := by
      change transport U V l _ z = _
      simp only [transport,h.other.zero,mul_one]
      rfl
    rw [e₁,e₁,e₂,e₂,path]
    abel
  refine ⟨A 0,hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)⟩
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (A 0) hε)] with g hg
  rw [he,sub_zero]
  exact (A g - A 0).le_of_opNorm_le
    (le_of_lt (by rw [← dist_eq_norm]; exact hg : ‖A g - A 0‖ < ε)) g

end Relations

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
