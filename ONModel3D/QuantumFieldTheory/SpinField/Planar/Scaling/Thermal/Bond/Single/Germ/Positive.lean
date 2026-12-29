module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Power

/-! Character form of the centered lattice comparison in the true free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}



open ProbabilityTheory
open XY (evaluation point)
open NonGaussian.Bridge.Arm (readCharge local_evaluation freeState_ginibre)

theorem mixedCov_sub (ν : Bond.State) (X Y : Observable) :
    mixedCov ν X Y = (∫ σ, X σ * Y σ ∂ν.toMeasure) -
      (∫ σ, X σ ∂ν.toMeasure) * (∫ σ, Y σ ∂ν.toMeasure) := by
  simp only [mixedCov,Infrared.center,ContinuousMap.sub_apply,ContinuousMap.const_apply,sub_mul]
  erw [integral_sub ((X.continuous.mul Y.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ((Y.continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _),integral_const_mul]
  rfl

theorem mixedCov_eq (ν : Bond.State) (X Y : Observable) :
    mixedCov ν X Y = covariance X Y ν.toMeasure := by
  rw [mixedCov_sub,covariance_eq_sub (X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (Y.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))]
  rfl

def sourcePair (p q : Site) : XY.Charge Site := evaluation p / evaluation q

theorem link_charge (p q : Site) (σ : SpinConfiguration 2) :
    link p q σ = XY.re (sourcePair p q (fun z => point (σ z))) := by
  rw [link_read,XY.inner_eq]
  rfl

theorem mixedCov_charge (ν : Bond.State) (p q x y : Site) :
    let a := sourcePair p q
    let b := sourcePair x y
    mixedCov ν (link p q) (link x y) =
      (readCharge ν (a*b) + readCharge ν (a/b)) / 2 - readCharge ν a * readCharge ν b := by
  intro a b
  have hh (σ : SpinConfiguration 2) :
      link p q σ * link x y σ =
      (XY.re ((a*b) (fun z => point (σ z))) + XY.re ((a/b) (fun z => point (σ z)))) / 2 := by
    rw [link_charge,link_charge]
    let w := fun z => point (σ z)
    change XY.re (a w) * XY.re (b w) = (XY.re (a w * b w) + XY.re (a w / b w)) / 2
    rw [XY.real_mul,XY.real_div]
    ring
  have hi (c : XY.Charge Site) :
      Integrable (fun σ : SpinConfiguration 2 => XY.re (c (fun z => point (σ z)))) ν.toMeasure :=
    (XY.continuous_re.comp ((map_continuous c).comp
      (continuous_pi fun z => point.continuous.comp (continuous_apply z)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [mixedCov_sub]
  simp only [hh,integral_div,integral_add (hi _) (hi _)]
  simp only [link_charge]
  rfl

theorem link_nonneg (hν : IsFreeBoundaryState betaChi ν) (p q x y : Site) :
    0 ≤ mixedCov ν (link p q) (link x y) := by
  rw [mixedCov_charge,free_unique hν NonGaussian.Threshold.free_at_chi]
  have hb := freeState_ginibre NonGaussian.Threshold.betaChi_pos.le
    ((local_evaluation p).div (local_evaluation q)) ((local_evaluation x).div (local_evaluation y))
  unfold sourcePair
  linarith only [hb]

theorem edge_nonneg (hν : IsFreeBoundaryState betaChi ν) (e : LatticeBond) (x y : Site) :
    0 ≤ mixedCov ν (bondValue 2 e) (link x y) := link_nonneg hν e.1 (target e) x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
