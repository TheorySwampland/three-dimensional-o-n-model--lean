module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Transfer

/-! A fixed ratio between the aperture and the first mirror
changes the price by a constant. Each comparison uses the
ordinary prediction inside an enlarged free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}

theorem Price.expand (h : Price l N s p A X) (hs : s ≤ r) :
    ∀ᶠ i in l, IsBoundedObservable (X i) ∧ DependsOn (X i) (box ⌊r*N i⌋₊ : Set Site) :=
  h.mono fun _ hi => ⟨hi.1,hi.2.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)))))⟩

theorem Price.raise (h : Price l N s p A X) (hs : 0 < s) (hs' : s ≤ 1) (hd : p ≤ d) :
    Price l N s d A X := by
  filter_upwards [h] with i hi
  exact ⟨hi.1,hi.2.1,(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.le hs' hd)
    (prediction_nonneg ..)).trans hi.2.2⟩

theorem Price.sub (hx : Price l N s p A X) (hy : Price l N s p B Y)
    (hn : Tendsto N l atTop) (hs : 0 < s) :
    Price l N s p (A+B) (fun i => X i - Y i) := by
  filter_upwards [hx,hy,((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually_gt_atTop 0]
    with i hi hj hk
  refine ⟨hi.1.sub hj.1,fun _ _ e => congrArg₂ (· - ·) (hi.2.1 e) (hj.2.1 e),?_⟩
  have hh := prediction_sub_le_of_integrable hk hi.1.1 hj.1.1
    (hi.1.integrable _) (hj.1.integrable _)
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le p)).trans ?_
  rw [mul_add]
  exact add_le_add hi.2.2 hj.2.2

theorem enlargement (hn : Tendsto N l atTop) (hA : 0 < A) (hD : 0 < D) (p : ℕ) :
    ∃ B > (0:ℝ), ∀ s > (0:ℝ), ∀ r ∈ Set.Icc s (D*s), ∀ X : ι → Probe,
      Price l N s p A X → Price l N r p B X := by
  obtain ⟨C,hC,hc⟩ := predictionComparison Current.bounded_twist
  refine ⟨D^p * (C*A),by positivity,?_⟩
  rintro s hs r ⟨hr,hr'⟩ X hx
  filter_upwards [hx,hx.expand hr,((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually hc]
    with i hi hj hk
  have he := hk _ hi.1 hi.2.1 ⌊r*N i⌋₊
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
  refine ⟨hj.1,hj.2,(mul_le_mul (pow_le_pow_left₀ (hs.le.trans hr) hr' p) he
    (prediction_nonneg ..) (by positivity)).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi.2.2 hC.le) (pow_nonneg hD.le p))
  exact le_of_eq (by dsimp only [Function.comp_apply]; ring)

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
