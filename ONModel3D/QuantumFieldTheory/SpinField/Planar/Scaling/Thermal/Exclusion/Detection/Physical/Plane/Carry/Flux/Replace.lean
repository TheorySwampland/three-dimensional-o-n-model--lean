module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Wall

/-! In a separated angular reading replace the motion of one
letter by its own translation shell. The other letters are
kept fixed and are charged at one common radius. -/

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

def framed (Z : Experiment ι) (S : Marks) (t : ℝ) (k : Fin (S.length+2))
    (s : ℝ) (f : Point 2 → ℝ) (i : ι) :=
  value (Z.W i) (Z.centers S t i)
    (Function.update (Z.letters S i) k (Z.stencil (fun a => Z.letters S a k) (s/2) f i))

theorem replacement (hn : Tendsto Z.N l atTop)
    (hw : ∀ i, TestBound (Z.W i) 1)
    (hx : ∀ a, Walk.Priced l Z.N (fun i => Z.letters S i a))
    (ht : ∀ j, Widths l Z.N 3 C (Z.T j))
    (hr : 0 < r) (hu : r ≤ 1) (hc : ∀ᶠ i in l, Walk.Clear (Z.N i) r (Z.W i) (Z.centers S t i))
    (h : Accurate l Z.N Z.unit Z.T (fun i => Z.letters S i k)) (he : 0 < ε) :
    ∃ s ∈ Set.Ioo 0 r, ∃ f, Cutoff (s/2) f ∧
      ∀ᶠ z in steps l, |Z.translated S t k z - framed Z S t k s f z.2| ≤ ε := by
  let m := S.length+2
  obtain ⟨M,hM,h₀⟩ := Walk.costs hx hr hu
  obtain ⟨D,hD,hb⟩ := exterior_bound free_at_chi Current.bounded_twist
  let δ := ε/(D^m*M^(m-1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,⟨hs,hs'⟩,f,hf,h₁⟩ := h r hr δ hδ
  have hj : Tendsto Prod.snd (steps l) l := tendsto_snd.mono_left curry_le_prod
  obtain ⟨_,_,_,h₂⟩ := step_price Current.bounded_twist hn (hx k)
  obtain ⟨_,_,_,hY⟩ := hx k
  have h₃ := stencil_supported hn hY ht hs (hs'.le.trans hu) f
  have h₄ := hn.eventually_gt_atTop 0
  have h₅ := ((tendsto_nat_floor_mul_atTop _ hr).comp hn).eventually_ge_atTop 2
  refine ⟨s,⟨hs,hs'⟩,f,hf,?_⟩
  filter_upwards [hj.eventually h₀,hj.eventually hc,h₁,h₂ _ hr hu,
    hj.eventually h₃,hj.eventually h₄,hj.eventually h₅] with z h₀ hc h₁ h₂ h₃ h₄ h₅
  obtain ⟨ha,hd⟩ := hc.move (z := Z.centers S t z.2) hr h₄ (fun _ => by rw [dist_self]; positivity)
  have hW : IsBoundedObservable (Z.W z.2) := ⟨(hw _).1,1,(hw _).2⟩
  have hsub : (box ⌊s*Z.N z.2⌋₊ : Set Site) ⊆ box ⌊r*Z.N z.2⌋₊ :=
    Finset.coe_subset.mpr (Critical.Cut.box_subset
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hs'.le (Nat.cast_nonneg _))))
  rw [Experiment.translated,framed,value_sub (fun j => (h₀ j).1) _ h₂.1 h₃.1 hW]
  refine (value_update hb hD (hw _) hd ha (fun _ => h₅) (fun j => (h₀ j).1)
    (fun j => (h₀ j).2.1) k (fun j _ => (h₀ j).2.2) (h₂.1.sub h₃.1)
    (fun _ _ hm => congrArg₂ (· - ·) (h₂.2.1 hm) ((h₃.2.mono hsub) hm)) h₁).trans_eq ?_
  change D^m * (δ*M^(m-1)) = ε
  unfold δ
  field_simp

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
