module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Information
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
import Mathlib.Tactic.Ring

/-! The total Fisher cost of a panel is bounded by conditional information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy

open LayerBridge.Exterior (read)
open Budget.Trial
open InformationTheory
open scoped ENNReal

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag}

theorem information (X : ℝ) (hμ : ResamplesWindow β V μ) (hp : P ⊆ V)
    (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ W) :
    (∫⁻ p, ∫⁻ e, klDiv
        ((Trial.Magnetic.refined β μ X V D.toLeft D.toRight A p (P \ D.toLeft) e).toMeasure.map (LayerBridge.Exterior.read W))
        ((Trial.Magnetic.state β μ X V D.toLeft D.toRight A p).toMeasure.map (LayerBridge.Exterior.read W))
      ∂Trial.Magnetic.reading β μ X V D.toLeft D.toRight A p (P \ D.toLeft)
      ∂Magnetic.law μ X A) ≤ ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have hp' : P \ D.toLeft ⊆ V := sdiff_subset.trans hp
  have hw' : W \ D.toLeft ⊆ V := sdiff_subset.trans hw
  have ha' (j) (hj : j ∈ A) : j.2.1 ⊆ V := (ha j hj).trans hw
  have he : Magnetic.Inside V (Magnetic.labels D A) :=
    Magnetic.inside_labels.mpr ⟨hd, ha'⟩
  refine (Shell.Fisher.expected_kl μ X hμ (true_subset hd) hp' (white_subset hd) ha'
    disjoint_sdiff hw (hpw.mono_left sdiff_subset)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Shell.labels_eq, ← Magnetic.local_cmi _ _ (Magnetic.inside_truth.mpr hp') he
    (Magnetic.inside_truth.mpr hw'), ← Magnetic.local_cmi_old]
  have hm := Trial.Magnetic.submodular hμ X
  refine (hm.cmi_mono (image_mono _ (image_mono _ (sdiff_subset :
    P \ D.toLeft ⊆ P))) (Subset.refl _) (Magnetic.old_disjoint
      (truth_disjoint (hpw.mono_right (sdiff_subset : W \ D.toLeft ⊆ W))))).trans ?_
  refine process hm (Magnetic.old_disjoint (truth_disjoint hpw)) (Magnetic.old_fresh _ _) ?_
  apply Trial.Magnetic.private_channels hμ X
  intro j hj
  have hs : Magnetic.support j ⊆ W := by
    rcases mem_union.mp hj with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact ha k hk
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact singleton_subset_iff.mpr (mem_sdiff.mp hx).1
  exact fun x hx => mem_toLeft.mpr (mem_toLeft.mpr
    (mem_union_right _ (Magnetic.mem_old.mpr ((mem_truth _ _).mpr (hs hx)))))

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy

open LayerBridge.Exterior (read continuous_read)
open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision (signal)
open ProbabilityTheory InformationTheory
open scoped ENNReal

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag} {X a : ℝ}

theorem mask (hx : 0 < X) (ha : 0 < a) (hμ : ResamplesWindow β V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hA : ∀ j ∈ A, j.2.1 ⊆ W) (w : Axis W → ℝ) (hw' : ∀ i, w i ≤ 1) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (∑ i, w i *
      Shell.Fisher.more β μ X V D.toLeft (P \ D.toLeft) D.toRight A (color W)
        (speed W X a) (speed W X a) p t i) ∂Magnetic.law μ X A) ≤
      ENNReal.ofReal (2 * (X / a) * cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  let Q := P \ D.toLeft
  have hQ : Q ⊆ V := sdiff_subset.trans hp
  have hm : Measurable (fun q : ℝ × Magnetic.Sample => ENNReal.ofReal (∑ i, w i *
      Shell.Fisher.more β μ X V D.toLeft Q D.toRight A (color W)
        (speed W X a) (speed W X a) q.2 q.1 i)) :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (Shell.Fisher.measurable_more μ X _ hQ _ _ (color_continuous W) _ _ i)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ENNReal.ofReal_mul (mul_nonneg zero_le_two (div_pos hx ha).le)]
  refine le_trans ?_ (mul_le_mul_right (information X hμ hp hw hd hpw hA) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  exact mask_single hx ha w hw'
    (Trial.Magnetic.state β μ X V D.toLeft D.toRight A p)
    (Trial.Magnetic.angleLaw β μ X V D.toLeft D.toRight A p Q)
    (Trial.Magnetic.refined β μ X V D.toLeft D.toRight A p Q)
    (Trial.Magnetic.refined_measurable ..) (Trial.Magnetic.mixture μ X D.toRight A p hQ).symm

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy

open Budget.Trial

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag} {X a C : ℝ}

theorem bound (hx : 0 < X) (hc : X ≤ C) (ha : 0 < a) (hμ : ResamplesWindow β V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hA : ∀ j ∈ A, j.2.1 ⊆ W) :
    let G := fun x s => Pulse.price β μ X V D.toLeft P (D.toRight ∪ (panel W a s).read.toRight) A x
    (∀ x ∈ W, IntegrableOn (G x) (Set.Icc (0:ℝ) 1)) ∧
      ∑ x ∈ W, (∫ s in Set.Icc (0:ℝ) 1, G x s) ≤
        12 * cmi (Shell.H μ X V) (truth P) D (truth W) * (C / a) := by
  intro G
  let I := cmi (Shell.H μ X V) (truth P) D (truth W)
  have hi : 0 ≤ I := (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hpw)
  have hk : 0 ≤ 2 * (X / a) * I := mul_nonneg (mul_nonneg zero_le_two (div_pos hx ha).le) hi
  have hm (z : Axis W) : Shell.Fisher.marker W z ≤ 1 := by
    simp [Shell.Fisher.marker]
  have hb := mask hx ha hμ hp hw hd hpw hA (Shell.Fisher.marker W) hm
  obtain ⟨hu,hv⟩ := Shell.Fisher.price_budget X hμ (true_subset hd) hp (white_subset hd)
    (fun j hj => (hA j hj).trans hw) hw (Subset.refl W) (color W) (fun _ _ => rfl)
    (speed W X a) (speed W X a) (fun s _ => (1+s)*a)
    (ae_of_all _ (curve_input X a W)) (ae_restrict_of_ae (distinct D.toRight W ha)) hk hb
  refine ⟨hu,hv.trans ?_⟩
  calc
    6 * (2 * (X / a) * I) = 12 * I * (X / a) := by ring
    _ ≤ 12 * I * (C / a) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc ha.le)
      (mul_nonneg (by norm_num) hi)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher
end
