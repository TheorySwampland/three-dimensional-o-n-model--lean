module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Replace

/-! Conservation makes the limiting flux independent of the
aperture. This permits a different annular cutoff for every
accuracy in the true angular comparison. -/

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
open Stress.Fixed.Shell (mirror_smul)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (rescale shell_scale shell_linear stencil_price)
open Wall.Separation.Patch.Analytic.Parallel.Experiment renaming Window → Cutoff
open Wall.Separation.Patch.Analytic.Parallel (shell work reaction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment
  (stencil_supported rate impulse actuate work_actuate)
open Delete.Exterior.Packing (History)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}
variable {Z : Experiment ι} {S : Marks} {t : ℝ}
    {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)} {k : Fin (S.length+2)}

private theorem approximate (h : Z.Fits (U : Filter ι) p d A B C)
    (hw : ∀ i, TestBound (Z.W i) 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct S) (hi : Within shell S) (ht : Z.RegularTime t) (hk : Experiment.rate S k ≠ 0)
    (hh : Reflected (U : Filter ι) Z.N Z.unit Z.T (fun i => Z.letters S i k))
    (he : 0 < ε) :
    ∃ f, Z.Flat S t (impulse S k) f ∧ ∀ᶠ z in steps (U : Filter ι),
      dist (Experiment.rate S k * Z.translated S t k z) (work (Z.traction U S t) f) < ε := by
  have hx := h.priced hA hB hC S
  obtain ⟨_,_,hD,hY⟩ := hx k
  have he' := hh.wall h.positive h.grows hD hC hY h.stress
  obtain ⟨r,hr,hu,hg⟩ := h.clear hd hi ht.1 ht.2
  let q := min r Z.unit
  have hq : 0 < q := lt_min hr h.positive
  have hq' : q ≤ r := min_le_left ..
  have hc : ∀ᶠ i in (U : Filter ι), Walk.Clear (Z.N i) q (Z.W i) (Z.centers S t i) := by
    filter_upwards [hg] with i h'
    have hm := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) (Z.N i))
    exact ⟨fun _ _ h'' => (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_lt (h'.far h''),
      fun j => (h'.away j).mono fun _ ha => (mul_le_mul_of_nonneg_left hm (by norm_num)).trans ha⟩
  have hpos := abs_pos.mpr hk
  obtain ⟨s,⟨hs,hs'⟩,f,hf,h₀⟩ := replacement h.grows hw hx h.stress hq (hq'.trans hu)
    hc he' (div_pos (half_pos he) hpos)
  obtain ⟨ha,hg'⟩ := hf.isolates h.positive
    ((half_lt_self hs).le.trans (hs'.le.trans (min_le_right ..))) (h.active_center hi ht hk)
    (fun _ hj => (half_lt_self hs).trans_le (hs'.le.trans (hq'.trans (h.slot_gap hr hg hj))))
  refine ⟨_,hg',?_⟩
  rw [work_actuate hf]
  have hj : Tendsto Prod.snd (steps (U : Filter ι)) (U : Filter ι) :=
    tendsto_snd.mono_left curry_le_prod
  have hl := (h.stencil_limit Current.bounded_twist hw hA hB hC hd hi ht k hf ha).const_mul
    (Experiment.rate S k)
  filter_upwards [h₀,hj.eventually (Metric.tendsto_nhds.mp hl _ (half_pos he))]
    with z h₁ h₂
  refine (dist_triangle _ (Experiment.rate S k * framed Z S t k s f z.2) _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt ?_ h₂).trans_eq (add_halves ε)
  rw [Real.dist_eq,← mul_sub,abs_mul]
  exact (le_div_iff₀' hpos).mp h₁

theorem one (h : Z.Fits (U : Filter ι) p d A B C)
    (hw : ∀ i, TestBound (Z.W i) 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct S) (hi : Within shell S) (ht : Z.RegularTime t) (hk : Experiment.rate S k ≠ 0)
    (hh : Reflected (U : Filter ι) Z.N Z.unit Z.T (fun i => Z.letters S i k))
    (hz : Z.Silent S t (Z.traction U S t)) :
    ∃ f, Z.Flat S t (impulse S k) f ∧
      Tendsto (fun z => Experiment.rate S k * Z.translated S t k z) (steps (U : Filter ι))
        (𝓝 (work (Z.traction U S t) f)) := by
  have he {ε : ℝ} (hp : 0 < ε) := approximate h hw hA hB hC hd hi ht hk hh hp
  obtain ⟨f,hf,_⟩ := he one_pos
  refine ⟨f,hf,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨g,hg,hu⟩ := he hε
  have hc (j) : ContinuousOn (Z.traction U S t j) (Z.free S t) :=
    continuousOn_const.mul (h.field_continuous Current.bounded_twist hw hA hB hC hd hi ht j)
  rw [hf.compare hg h.positive hc hz]
  exact hu

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
