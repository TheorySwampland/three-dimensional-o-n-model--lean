module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Probability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
import Mathlib.Tactic.Linarith

/-! A lattice bound on the failure probability after pinning a wall. -/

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

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable {ν : Channel.State} {U J Q : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag} {v : ℝ} {j : Tag}

variable (β) in
def smallWall (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (v : ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ σ, (∫⁻ y, ENNReal.ofReal (excess v
    (centeredValue (state β ν X U J ∅ ∅ (blank σ)) X D A y (fun _ => 1))) ∂referenceLaw) ≤ b

variable (β) in
def smallTrial (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (j : Tag) (v : ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ σ i, (∫⁻ y, ENNReal.ofReal (excess v
    (centeredValue (state β ν X U J ∅ ∅ (blank σ)) X D A y (Signs.Tail.clipped j i)))
      ∂referenceLaw) ≤ b

theorem conditional_bound (ν : Channel.State) (X : ℝ) (σ : Channel.Field)
    (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1) {b c : ℝ≥0∞}
    (hw : smallWall β ν X U (J ∪ Q) D A v b) (hm : smallTrial β ν X U J D A j v c) :
    (∫⁻ y, (bad β ν X U J D A j Q v).indicator (1 : Sample → ℝ≥0∞) (Joint.attach σ y) *
      ENNReal.ofReal (ratio β ν X U J D A (Joint.attach σ y)) ∂referenceLaw) ≤ 2 * (b + c + c) := by
  have h : (∫⁻ y, ENNReal.ofReal (totalExcess β ν X U J D A (Joint.attach σ y) Q v j)
      ∂referenceLaw) ≤ b + c + c := by
    apply totalExcess_le ν X D A σ v j
    · intro x
      apply le_trans _ (hw (fillRegion Q σ x))
      refine lintegral_mono fun y => le_of_eq ?_
      exact congrArg (fun r => ENNReal.ofReal (excess v r))
        (centered_one ν X U (J ∪ Q) D A (fill Q (Joint.attach σ y,x))).symm
    · intro i
      apply le_trans _ (hm σ i)
      refine lintegral_mono fun y => le_of_eq ?_
      exact congrArg (fun r => ENNReal.ofReal (excess v r))
        (centered_trial ν X U J D A (Joint.attach σ y) j i).symm
  apply le_trans _ (mul_le_mul_right h 2)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  by_cases hp : Joint.attach σ y ∈ bad β ν X U J D A j Q v
  · have ht := ENNReal.ofReal_le_ofReal (ratio_le_excess ν X D A (Joint.attach σ y) j hq hv hv' hp)
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at ht
    simpa only [Set.indicator_of_mem hp,Pi.one_apply,one_mul] using ht
  simp only [Set.indicator_of_notMem hp,zero_mul,zero_le]

theorem bad_real_le (X : ℝ) (hν : ResamplesWindow β U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    (hj : j.2.1 ⊆ U) (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hw : smallWall β ν X U (J ∪ Q) D A v (ENNReal.ofReal b))
    (hm : smallTrial β ν X U J D A j v (ENNReal.ofReal b)) :
    (Magnetic.law ν X B).real (bad β ν X U J D A j Q v) ≤ 6 * b := by
  let E := bad β ν X U J D A j Q v
  let f := E.indicator (1 : Sample → ℝ≥0∞)
  have he : MeasurableSet E := measurableSet_bad ν X U J D A j Q v
  have hf : Measurable f := measurable_const.indicator he
  have hu : On J D A f := by
    intro p q h₁ h₂ h₃
    have h : p ∈ E ↔ q ∈ E := Iff.of_eq (bad_on ν X J Q v hd ha hj p q h₁ h₂ h₃)
    by_cases hp : p ∈ E
    · rw [show f p = 1 from Set.indicator_of_mem hp _,show f q = 1 from Set.indicator_of_mem (h.mp hp) _]
    · exact (Set.indicator_of_notMem hp _).trans (Set.indicator_of_notMem (mt h.mpr hp) _).symm
  have h : Magnetic.law ν X B E ≤ 2 * (ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b) := by
    rw [← lintegral_indicator_one he,history X hν hJ hd ha hab hf hu]
    apply (lintegral_mono (fun σ => mul_le_mul_right (conditional_bound ν X σ hq hv hv' hw hm)
      (ENNReal.ofReal (density β ν X U J ∅ ∅ (blank σ))))).trans
    rw [lintegral_mul_const' _ _ (by finiteness),density_mass X hν hJ,one_mul]
  have hi := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add (by finiteness)
    (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hb] at hi
  change (Magnetic.law ν X B E).toReal ≤ _
  linarith

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

open LayerBridge.Surface (InRegion)
open PhaseDiagram
open Signs
open scoped InnerProductSpace

variable (β) in
structure Lattice (κ : Channel.State) (T : Finset Site) (A : Finset Tag)
    (m : Tag → ℝ) (B : Tag → Tag → ℝ) : Prop where
  inside : ∀ j ∈ A, j.2.1 ⊆ T
  single : ∀ j ∈ A, |j.2.2| / j.2.1.card *
    (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw β T XY.aligned).toMeasure) ≤ m j
  pair : ∀ j ∈ A, ∀ k ∈ A, |j.2.2| / j.2.1.card * (|k.2.2| / k.2.1.card) *
    (∑ x ∈ j.2.1, ∑ y ∈ k.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂κ.toMeasure) ≤ B j k

variable {κ ν : Channel.State} {U J T Q : Finset Site} {A : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ}

theorem Lattice.word (h : Lattice β κ T A m B) (hκ : Row β κ)
    (hB : ∀ i j, B i j = B j i) (hν : LayerBridge.Surface.InRegion β U ν) (hj : J ⊆ U)
    (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J) (X : ℝ) (p : Sample) :
    WordBound (state β ν X U J ∅ ∅ p) A m B := by
  intro ι _ S t k hS
  have hf : Continuous (fun σ => ∏ i ∈ S, leg (t i) (k i) σ) :=
    continuous_finsetProd S fun _ _ => continuous_leg ..
  have hs (σ τ : Channel.Field) (he : ∀ x ∈ T, σ x = τ x) :
      (∏ i ∈ S, leg (t i) (k i) σ) = ∏ i ∈ S, leg (t i) (k i) τ := by
    refine prod_congr rfl fun i hi => ?_
    have hu := h.inside _ (hS i hi)
    exact congrArg (fun u : SpinSpace 2 => u (k i))
      (Relay.reading_congr (fun x hx => he x (hu hx)) (t i).2.2)
  rw [Substitute.plain_mean hν hj ht hn X p hf hs]
  have : Coupling β := ⟨hκ.pos,hκ.le⟩
  exact Wick.wall hκ h.inside h.single h.pair hB p.1.1 S t k hS

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

open LayerBridge.Surface (InRegion)

variable {κ ν : Channel.State} {X : ℝ} {U J T Q : Finset Site}
    {D : Finset White.Tag} {A R : Finset Tag} {c : Copies X D 1} {j : Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {r q : ℕ} {b v : ℝ}

/-- Compare two posteriors with the same pins before and after using
all local Gaussian and magnetic answers. The actual experiment may
include further magnetic windows. -/
theorem pinned (hκ : Row β κ) (hν : LayerBridge.Surface.InRegion β U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J) (hq : Q ⊆ T)
    (hw : Lattice β κ (T \ Q) (A ∪ c.labels) m B)
    (hs : Lattice β κ T (insert j A ∪ c.labels) m B)
    (hB : ∀ i k, B i k = B k i) (hc : Disjoint (insert j A) c.labels)
    (hj : j ∉ A) (ha : A ⊆ R) (h : Control A c j m B r q b)
    (hv : 0 < v) (hv' : v ≤ 1) :
    (Magnetic.law ν X R).real (bad β ν X U J D A j Q v) ≤
      6 * allowance v b r (insert j A) q := by
  have hu : T ⊆ U := ht.trans sdiff_subset
  have hd := old_white_inside c hw.inside
  have hq' := hq.trans ht
  have hu' := union_subset hJ (hq.trans hu)
  have ht' := pinned_remainder ht hn Q
  refine bad_real_le X (hν U (Subset.refl _)).window hJ
    (fun i hi => hu (mem_sdiff.mp (hd i hi)).1)
    (fun i hi => (hw.inside i (mem_union_left _ hi)).trans (sdiff_subset.trans hu)) ha
    ((hs.inside j (mem_union_left _ (mem_insert_self _ _))).trans hu) hq'
    hv hv' (allowance_nonneg hv h.nonneg _ _ _) ?_ ?_
  · intro σ
    exact h.wall_le hc (hw.word hκ hB hν hu' ht'.1 ht'.2 X (blank σ)) hB hv
  · intro σ i
    exact h.trial_le hc (hs.word hκ hB hν hJ ht hn X (blank σ)) hB hj hv i

end Joint

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
