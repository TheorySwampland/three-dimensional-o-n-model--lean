module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper.Reverse

/-! On a finite translated interval the single shoulder is bounded by the
site charge. Its logarithmic radius is bounded on the same interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Probe.Straight.Edge
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

theorem local_free (hs : StripEntropy S M) (β u l : ℝ) :
    IntegrableOn (fun z => freeSlope S β (u+z)) (Icc 0 l) := by
  let F (p : ℝ × ℝ) := filletWeight β p.2 * isolated S (exp (u+p.1)) β p.2
  let G (θ : ℝ) := ‖filletWeight β θ‖ * (M+M)
  have hm : Measurable F :=
    ((show Continuous (filletWeight β) by unfold filletWeight; fun_prop).measurable.comp
      measurable_snd).mul (measurable_isolated hs
        (measurable_exp.comp (measurable_const.add measurable_fst)) β measurable_snd)
  have hg : Continuous G := by unfold G filletWeight; fun_prop
  have hi : IntegrableOn (fun z => ∫ θ in Ioc 0 β, F (z,θ)) (Icc 0 l) := by
    unfold IntegrableOn
    refine Integrable.of_bound
      (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 β))
        |>.aestronglyMeasurable) (∫ θ in Ioc 0 β, G θ) ?_
    refine .of_forall fun z => norm_integral_le_of_norm_le
      (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    refine .of_forall fun θ => ?_
    simp only [F,norm_mul,G]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [isolated,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (rootMean_abs_le hs.site _)
      (TwoSided.pressure_bound hs.site _ _))
  have hc : Continuous (fun z => tangentFactor β *
      (straightLog S (u+z) - pairLog S (u+z))) :=
    continuous_const.mul ((Probe.Straight.ceiling_continuous hs).sub
      (Probe.Straight.reading_continuous hs) |>.comp (continuous_const.add continuous_id))
  have hd : Continuous (fun z => 2 * exp (u+z)^2) := by fun_prop
  have hj : IntegrableOn (fun z => tangentFactor β *
      (straightLog S (u+z) - pairLog S (u+z))) (Icc 0 l) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hx := hi.continuousOn_mul hd.continuousOn isCompact_Icc
  exact hj.sub (hx.div_const β)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
