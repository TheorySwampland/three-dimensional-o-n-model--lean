module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Later

/-! A signed reading supported inside the conditioning cube has the same
plane forecast as the difference of two nonnegative continuous readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Wall.Separation.Patch.Density (part behind behind_bounded part_pair)
open Mixing (borel borel_zero borel_wave)
open Positive.Transfer (plane)
open Positive.Cross (wave)
open CenterPlane (observed observed_le dependsOn_of_observed)
open Stiffness.Markov (upper given)

variable {r p : ℕ} {X : Observable}

private theorem conditional_split (hr : 0 < r) (hd : r ≤ p) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (r-1) : Set Site)) :
    given Positive.Transfer.law (plane 0) (behind p X) =ᵐ[vacuum]
      given Positive.Transfer.law (plane 0) (behind p (part r X true)) -
        given Positive.Transfer.law (plane 0) (behind p (part r X false)) := by
  have hm := observed_le 2 (plane 0)
  have hI (b) : Integrable (behind p (part r X b)) vacuum :=
    (behind_bounded (.of_continuous (part r X b).continuous) _).integrable Positive.Transfer.law
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((behind_bounded hx p).integrable Positive.Transfer.law)
    (fun _ _ _ => (integrable_condExp.sub integrable_condExp).integrableOn) ?_
    ((stronglyMeasurable_condExp.sub stronglyMeasurable_condExp).aestronglyMeasurable)
  intro A hA _
  let Y : Observable := A.indicator (fun _ => 1)
  have hY : IsBoundedObservable Y := by
    refine ⟨measurable_const.indicator hA.1,1,fun σ => ?_⟩
    by_cases he : σ ∈ A <;> simp [Y,he]
  have hu : DependsOn Y (upper 2 0) := by
    have hh : DependsOn Y (plane 0) := dependsOn_of_observed (measurable_const.indicator hA)
    exact hh.mono (Stiffness.Markov.level_subset_upper ..)
  have he (F : Observable) : (∫ σ, F σ * Y σ ∂vacuum) = ∫ σ in A, F σ ∂vacuum := by
    rw [← integral_indicator hA.1]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases hi : σ ∈ A <;> simp [hi,Y]
  simp only [given,Pi.sub_apply]
  rw [integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hm (hI true) hA,setIntegral_condExp hm (hI false) hA]
  simpa only [he] using (part_pair hr hd hx hs hY hu).symm

theorem borel_split (hr : 0 < r) (hd : r ≤ p) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (r-1) : Set Site)) :
    borel p X = wave p (part r X true) - wave p (part r X false) := by
  rw [← borel_wave,← borel_wave]
  refine Lp.ext ?_
  have hh (b) := borel_zero (.of_continuous (part r X b).continuous) p
  exact (borel_zero hx p).trans ((conditional_split hr hd hx hs).trans
    (((hh true).sub (hh false)).symm.trans (Lp.coeFn_sub _ _).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
