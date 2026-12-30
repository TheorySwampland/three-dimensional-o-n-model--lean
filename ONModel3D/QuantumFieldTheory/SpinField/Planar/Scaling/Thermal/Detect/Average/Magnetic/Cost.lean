module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Divergence and bit costs for the conditional information of thermal reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy
open Substitute (divergence bitCost)

variable {ν : Channel.State} {U J P Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem cmi_divergence (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hq : Q ⊆ U \ (J ∪ P)) :
    let g := fun p => Substitute.divergence (reference 2 Q)
      (nextDensity β ν X U (J ∪ P) D A p Q) (nextDensity β ν X U J D A p Q)
    Integrable g (Magnetic.law ν X A) ∧
      cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (old (truth Q)) =
        ∫ p, g p ∂Magnetic.law ν X A := by
  intro g
  have hh : Disjoint Q (J ∪ P) :=
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hq hi)).2
  have h₀ := hh.mono_right (show J ⊆ J ∪ P from subset_union_left)
  have h₁ := (hh.mono_right (show P ⊆ J ∪ P from subset_union_right)).symm
  have h := average_cmi hν X (inside_truth.mpr hp) (inside_record hj hd ha)
    (inside_truth.mpr (hq.trans sdiff_subset)) (old_disjoint (truth_disjoint h₁))
    (refresh_fill Q) (refines_truth _ _)
  dsimp only at h
  simp only [logChange,truth_record,labels_right,conditional_fill ν X hd ha hh,
    conditional_fill ν X hd ha h₀] at h
  have he (p : Sample) (e : Pattern 2 Q) :=
    ratio_truth (β := β) ν X U (J ∪ P) Q D A p e
  dsimp only at he
  have hc (p : Sample) := angleCost_eq (β := β) ν X D A p hq
  dsimp only at hc
  simp only [he,hc] at h
  exact h

theorem cmi_bitCost (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hs : j.2.1 ⊆ U) (hn : j ∉ A) :
    let g := fun p => Substitute.bitCost (prediction β ν X U (J ∪ P) D A p j) (prediction β ν X U J D A p j)
    Integrable g (Magnetic.law ν X A) ∧
      cmi (H ν X) (old (truth P)) (labels (White.labels J D) A) (fresh {j}) =
        ∫ p, g p ∂Magnetic.law ν X A := by
  intro g
  have hc : Inside U (fresh {j}) :=
    inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hs
  have h := average_cmi hν X (inside_truth.mpr hp) (inside_record hj hd ha) hc
    (old_fresh ..) (bits_fresh White.base j) (refines_fresh _ j)
  dsimp only at h
  have he (p : Sample) (y : Relay.Bit) := ratio_fresh (β := β) ν X U (J ∪ P) D hn p y
  dsimp only at he
  have hc' (p : Sample) :=
    bitCost_eq (prediction_bound (β := β) ν X U (J ∪ P) D A p j) (prediction_bound (β := β) ν X U J D A p j)
  simp only [logChange,truth_record,labels_right,conditional_replace ν X _ hd ha hn,he,hc'] at h
  exact h

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory

variable (ν : Channel.State) (X : ℝ) {U J : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) {P : Finset Site}

theorem mixture_new (hP : P ⊆ U \ J) :
    update β ν X U J D A p P ∘ₘ reading β ν X U J D A p P =
      (state β ν X U J D A p).toMeasure := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Kernel.const_apply,integral_reading_density ν X D A p hP]
  exact (integral_split ν X D A p hP F.continuous).symm

theorem mixture_erase (U J P : Finset Site) :
    update β ν X U J D A p P ∘ₘ reading β ν X U J D A p P =
      update β ν X U J D A p (P \ J) ∘ₘ reading β ν X U J D A p (P \ J) := by
  ext s hs
  have h (T : Finset Site) :
      (update β ν X U J D A p T ∘ₘ reading β ν X U J D A p T) s =
        ∫⁻ η, ENNReal.ofReal (posterior β ν X U J D A p η) *
          update β ν X U J D A p T (LayerBridge.Exterior.read T (fillRegion (U \ J) p.1.1 η)) s
            ∂reference 2 (U \ J) := by
    let κ := update β ν X U J D A p T
    have hk := κ.measurable_coe hs
    rw [Measure.bind_apply hs κ.aemeasurable,reading,
      lintegral_map hk (LayerBridge.Exterior.continuous_read T).measurable]
    exact lintegral_state ν X U J D A p (hk.comp (LayerBridge.Exterior.continuous_read T).measurable)
  rw [h,h]
  have he : J ∪ (P \ J) = J ∪ P := union_sdiff_self_eq_union
  refine lintegral_congr fun η => ?_
  simp only [update_apply,he,fill_erase p P η]

theorem mixture (hP : P ⊆ U) :
    update β ν X U J D A p P ∘ₘ reading β ν X U J D A p P =
      (state β ν X U J D A p).toMeasure :=
  (mixture_erase ν X D A p U J P).trans
    (mixture_new ν X D A p (sdiff_subset_sdiff hP (Subset.refl _)))

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2)

theorem measurable_prediction :
    Measurable fun p => prediction β ν X U J D A p j i :=
  ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)).stronglyMeasurable
    |>.integral_kernel (κ := stateKernel β ν X U J D A) |>.measurable

variable {U J} {Q : Finset Site} {v : ℝ}

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
