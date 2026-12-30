module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.One

/-! A common reflected identity for the moving letter and all
three components of a conserved column implies the directional
Ward equation with every finite history of insertions. -/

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
open Wall.Separation.Patch.Analytic.Parallel.Experiment
  (centralRow row_scale rescale_widths)
open Wall.Separation.Patch.Analytic.Parallel (probes)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}
variable {Z : Experiment ι} {S : Marks} {t : ℝ}
    {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)} {k : Fin (S.length+2)}
variable {u : ℝ}

structure Laws (l : Filter ι) (N : ι → ℕ) (r : ℝ) (T : Fin 3 → ι → Probe)
    (X : ι → Probe) : Prop where
  point : Reflected l N r T X
  stress : ∀ j, Reflected l N r T (T j)
  conserved : Thin l N (centralRow N T)

theorem Laws.scale (h : Laws l N 1 T X) (hu : 0 < u) :
    Laws l N u (rescale u T) X := by
  refine ⟨h.point.scale hu,fun j => ((h.stress j).scale hu).linear (u^3),?_⟩
  intro δ hδ hδ'
  have he := (h.conserved δ hδ hδ').const_mul |u^3|
  rw [mul_zero] at he
  exact he.congr fun i => by rw [row_scale,mirror_smul]

theorem Laws.letter (h : Laws l Z.N Z.unit Z.T Z.X)
    (hk : Experiment.rate S k ≠ 0) :
    Reflected l Z.N Z.unit Z.T (fun i => Z.letters S i k) := by
  cases k using Fin.cases with
  | zero => exact h.point
  | succ k =>
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k =>
      simp only [Experiment.letters,probes,Parallel.join,Fin.cons_succ]
      exact h.stress _

theorem Laws.first (hz : Laws (U : Filter ι) Z.N Z.unit Z.T Z.X)
    (h : Z.Fits (U : Filter ι) p d A B C) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) : Z.First U := by
  let : (steps (U : Filter ι)).NeBot := by
    constructor
    intro he
    have hf : ∀ᶠ _ in steps (U : Filter ι), False := by rw [he]; simp
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  let V := Ultrafilter.of (steps (U : Filter ι))
  have hV : (V : Filter (ℝ × ι)) ≤ steps (U : Filter ι) := Ultrafilter.of_le _
  have hb := Current.bounded_twist
  have hdv := h.centered hb hC hV hz.conserved
  refine h.first_of_divergence hb hw hA hB hC hV hdv ?_
  intro s hd hi t ht k
  by_cases hk : Experiment.rate s k = 0
  · refine ⟨fun _ => 0,⟨contDiff_const,fun _ _ => rfl,fun j => ?_⟩,?_⟩
    · exact .of_forall fun _ => by simp [impulse,hk]
    simp only [hk,zero_mul,work,reaction,fderiv_const_apply,zero_apply,
      Finset.sum_const_zero,integral_zero]
    exact tendsto_const_nhds
  have hd' := distinct Delete.Exterior.Shell.fraction_pos hd
  have hs := h.silent hb hw hA hB hC hV hd' hi ht hdv
  obtain ⟨f,hf,hg⟩ := one h hw hA hB hC hd' hi ht hk (hz.letter hk) hs
  exact ⟨f,hf,hg.mono_left hV⟩

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
