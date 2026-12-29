module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-! Translation of an absolutely integrable density is continuous
in the first moment, without a regularity hypothesis on the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {F : E → ℝ} {v : ℕ → E}

theorem moved (hi : Integrable F μ) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |F (x + v n) - F x| ∂μ) atTop (𝓝 0) := by
  let g : C(E, C(E,E)) :=
    (ContinuousMap.mk (fun a : E × E => a.2 + a.1) (by fun_prop)).curry
  have hp (z : E) : MeasurePreserving (g z) μ μ := measurePreserving_add_right μ z
  let y := hi.toL1 F
  let L := fun z => Lp.compMeasurePreserving (g z) (hp z) y
  have hc : Continuous L :=
    continuous_const.compMeasurePreservingLp g.continuous hp (by simp)
  have ht : Tendsto (fun n => dist (L (v n)) (L 0)) atTop (𝓝 0) := by
    simpa only [dist_self,Function.comp_apply] using ((hc.tendsto 0).comp hv).dist
      (tendsto_const_nhds (x := L 0))
  refine ht.congr fun n => ?_
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving y (hp (v n)),
    Lp.coeFn_compMeasurePreserving y (hp 0), (hp (v n)).quasiMeasurePreserving.ae
      hi.coeFn_toL1,hi.coeFn_toL1] with x ha hb hx hy
  change L (v n) x = y (x + v n) at ha
  change L 0 x = y (x + 0) at hb
  change y (x + v n) = F (x + v n) at hx
  change y x = F x at hy
  rw [ha,hb,add_zero,hx,hy,Real.dist_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
