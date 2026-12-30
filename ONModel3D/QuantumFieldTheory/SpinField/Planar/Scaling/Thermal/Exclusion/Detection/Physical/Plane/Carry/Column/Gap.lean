module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Sample

/-! The support of a template may be wider than its translation
step. Estimate the Taylor remainder using the support radius
and retain the exact common step in the linear term. -/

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
open Critical
open Selection.Network.Mobius (Table Inner)
open Selection.Network.Mobius.Table (Clean clean_mono clean_finite)
open Selection.Network.Eliminate.Origin.Cap
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column Location)
open Equator.Loop.Time.Light.Plane (count)
open QFTInfra.LatticeMaximalCorrelation (incr)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (centralRow)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (jump)
open Stress.Fixed.Construction.Displacement (InBox central)
open Stress.Fixed.Shell (mirror_smul mirror_bound_of_twist)
open scoped Classical Topology

namespace Flux

open Stress.Fixed.Construction
open Wall.Separation.Patch.Analytic.Parallel.Experiment

variable {n w r h : ℕ} {a M : ℝ} {X : Probe} {Y : Fin 3 → Probe}

theorem moved (hX : InBox (freeState betaChi) r X) (hw : w ≤ r) (j : Fin 3) :
    InBox (freeState betaChi) (r+r) (incr (jump j w) X) :=
  (hX.move free_at_chi (Critical.Cut.box_subset hw (CenterGap.jump_mem j w))).sub
    (hX.enlarge (Nat.le_add_right r r))

theorem drift_local (hY : ∀ j, InBox (freeState betaChi) r (Y j)) (hw : w ≤ r) (a : ℝ) :
    InBox (freeState betaChi) (r+r) (drift a w Y) :=
  (InBox.sum (S := Finset.univ) fun j _ => moved (hY j) hw j).smul _

private theorem defect_bound (hX : InBox (freeState betaChi) r X) (hw : w ≤ r)
    (hr : 0 < r) (hh : 8*r ≤ h) (ha : 0 < a) (j : Fin 3) :
    mirror (freeState betaChi) (CenterGap.defect j a w X) h ≤
      2*Displacement.cost*((r:ℝ)/h)^2/a*mirror (freeState betaChi) X (h/2) := by
  have hj := Critical.Cut.box_subset hw (CenterGap.jump_mem j w)
  have hu := hX.remainder free_at_chi hr hj
  have hs := ((hX.difference free_at_chi j).difference free_at_chi j).move
    free_at_chi (Displacement.negative_mem j)
  have hn := Critical.Cut.box_subset hr (Displacement.negative_mem j)
  rw [CenterGap.defect_eq]
  refine (Displacement.add_le free_at_chi ((hu.enlarge (by omega : r+r ≤ h)).smul _)
    ((hs.enlarge (by omega : r+1+1+1 ≤ h)).smul _)).trans ?_
  rw [mirror_smul,mirror_smul,abs_of_pos (by positivity : 0 < a⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (w:ℝ)/a/2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (Displacement.error_le free_at_chi hX hr hh hj) (by positivity))
    (mul_le_mul_of_nonneg_left (Displacement.second free_at_chi hX hr hh hn j j)
      (by positivity))).trans ?_
  have hv : (w:ℝ)*Displacement.rate^2 ≤ 2*Displacement.cost*(r:ℝ)^2 := by
    unfold Displacement.cost
    have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have h₂ : (w:ℝ) ≤ r := by exact_mod_cast hw
    have h₃ : (w:ℝ) ≤ 18*(r:ℝ)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg Displacement.rate)).trans_eq (by ring)
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₀ := mul_le_mul_of_nonneg_right hv (mirror_nonneg (freeState betaChi) X (h/2))
  field_simp
  linarith only [h₀]

theorem drift_bound (hY : ∀ j, InBox (freeState betaChi) r (Y j)) (hw : w ≤ r)
    (hr : 0 < r) (hh : 8*r ≤ h) (ha : 0 < a) (hl : a/2*n ≤ (w:ℝ))
    (hm : ∀ j, mirror (freeState betaChi) (Y j) (h/2) ≤ M) :
    mirror (freeState betaChi) ((n:ℝ) • ∑ j, central j (Y j)) h ≤
      2*(mirror (freeState betaChi) (drift a w Y) h +
        6*Displacement.cost*((r:ℝ)/h)^2/a*M) := by
  have hc := Displacement.cost_pos
  have hs (j) : InBox (freeState betaChi) h (CenterGap.defect j a w (Y j)) :=
    (((moved (hY j) hw j).enlarge (by omega : r+r ≤ h)).smul _).sub
      ((((hY j).central free_at_chi j).enlarge (by omega : r+1 ≤ h)).smul _)
  have he : drift a w Y - (∑ j, CenterGap.defect j a w (Y j)) =
      ((w:ℝ)/a) • ∑ j, central j (Y j) := by
    simp only [drift,CenterGap.defect,Finset.sum_sub_distrib,Finset.smul_sum,sub_sub_cancel]
  have hx := Displacement.sub_le free_at_chi
    ((drift_local hY hw a).enlarge (by omega : r+r ≤ h))
    (InBox.sum (S := Finset.univ) fun j _ => hs j)
  rw [he,mirror_smul,abs_of_nonneg (by positivity : 0 ≤ (w:ℝ)/a)] at hx
  rw [mirror_smul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hn : (n:ℝ) ≤ 2*((w:ℝ)/a) := by
    rw [← mul_div_assoc,le_div_iff₀ ha]
    linarith only [hl]
  refine (mul_le_mul_of_nonneg_right hn (mirror_nonneg ..)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hx.trans (add_le_add le_rfl ?_)) zero_le_two
  refine (Displacement.sum_le free_at_chi (S := Finset.univ) (fun j _ => hs j)).trans ?_
  have h₁ (j) := (defect_bound (hY j) hw hr hh ha j).trans
    (mul_le_mul_of_nonneg_left (hm j) (by positivity))
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h₁ j).trans_eq ?_
  rw [Fin.sum_univ_three]
  ring

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
