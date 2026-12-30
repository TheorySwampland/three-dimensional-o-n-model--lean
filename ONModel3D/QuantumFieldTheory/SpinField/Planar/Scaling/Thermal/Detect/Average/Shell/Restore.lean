module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity

/-! Relative restoration on one panel, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Restore

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Restore

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Magnetic (old localH labels)
open Bridge (tags)
open NonGaussian (boxSum)
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {U Λ W T S J P L B : Finset Site}
    {A : Finset Magnetic.Tag} {D : Finset White.Tag} {Y₀ Y : Panel}
    {F ε X Z N : ℝ} {k R : ℕ}

theorem cost (hν : Row β ν) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound β ν ε k F) (σ : SpinConfiguration 2) (Y₀ Y : Panel)
    (hμ : LayerBridge.Surface.InRegion β U (volumeLaw β Λ 0 σ)) (hΛ : U ⊆ Λ)
    (hj : J ⊆ U) (hw : W ⊆ U) (hp : P ⊆ U)
    (hl : J ⊆ L) (hl' : L ⊆ J ∪ W) (hf : B ⊆ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hy₀ : Y₀.Fits U Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hn : 1 ≤ N) (hsmall : 2*Z/X ≤ 1 / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (ht : Disjoint P W) (ht' : T ⊆ W) (hbox : ∀ x ∈ T, move x (box (R+1)) ⊆ W)
    (hg : Generated S (remain Y₀ Y T) (Magnetic.old (truth P) ∪
      (Magnetic.labels (White.labels L (remain Y₀ Y T)) A ∪ Magnetic.old (truth B))))
    (hS : ∀ x ∈ T, Disjoint S (move x (box (R+1)))) :
    let μ := volumeLaw β Λ 0 σ
    cmi (Magnetic.localH μ X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (remain Y₀ Y T)) A ∪ Magnetic.old (truth B))
      (Magnetic.old (interrupted Y T).read) ≤
    (T.card * (Z/X) * (F * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))) *
      (N^ε * cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W) + 1/N^k) := by
  intro μ
  have hr := (hμ U (Subset.refl _)).window
  let J₀ := cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W)
  have hj₀ : 0 ≤ J₀ := (Shell.submodular hr X).cmi_nonneg_of_disjoint (truth_disjoint ht)
  have hk := (generated hg)
  have hu := union_subset (hl'.trans (union_subset hj hw)) (hf.trans hw)
  have hs : (interrupted Y T).support ⊆ T := inter_subset_right
  have hv : Z/X ≤ 1 / NonGaussian.boxSum ν R := (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hz one_le_two) hx.le).trans hsmall
  have hd := retained_inside hw hy₀ hy T
  rw [union_comm _ (Magnetic.old (truth B)),Magnetic.truth_record]
  have hscale := hν.boxSum_pos R
  have ht₀ := zero_lt_one.trans_le hn
  refine (hprice σ (interrupted Y T) hmass hμ hΛ hu hp hd (fun j h => (ha j h).trans hw)
    hx hz hn hj₀ hv (interrupted_fits hw hy T)
    (limited_subset (limited hz hy₀ hy hy') (filter_subset _ _))
    (fun _ h h' => (mem_filter.mp h).2 (hs h'))
    (fun x h => (hbox x (hs h)).trans hw)
    (fun x h => (hS x (hs h)).mono_left hk.1)
    (fun x h j hj => (hS x (hs h)).mono (hk.2 j hj)
      (map_subset_map.mpr (PhaseDiagram.Pressure.box_succ R))) ?_).trans ?_
  · intro v _ x h
    exact restored_wall hr ht (hl.trans subset_union_left)
      (union_subset hl' (hf.trans subset_union_right)) ha hy.1 hy' ht'
      (B := ⟨(interrupted Y T).support,fun z => v*(interrupted Y T).weight z⟩)
      (hs.trans ht') (sdiff_subset.trans (hbox x (hs h)))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity))
      (by positivity)) (by positivity)

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Magnetic (Entry old localH labels)
open Bridge (tags)
open NonGaussian (boxSum)
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {V Λ W T S J P L F₀ : Finset Site}
    {A : Finset Magnetic.Tag} {G H : Finset Magnetic.Entry}
    {F ε X Z N p e : ℝ} {k R : ℕ}

theorem relative (hν : Row β ν) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound β ν ε k F) (σ : SpinConfiguration 2) (Y₀ Y : Panel)
    (s : Comparison (Magnetic.localH (volumeLaw β Λ 0 σ) X V) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (remain Y₀ Y T)) A) (Magnetic.old (truth F₀)) G H p e)
    (hμ : LayerBridge.Surface.InRegion β V (volumeLaw β Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hj : J ⊆ V) (hw : W ⊆ V) (hp : P ⊆ V)
    (hl : J ⊆ L) (hl' : L ⊆ J ∪ W) (hf : F₀ ⊆ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hn : 1 ≤ N) (hsmall : 2*Z/X ≤ 1 / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hprob : 0 ≤ p) (hprob' : p ≤ 1) (ht : Disjoint P W) (ht' : T ⊆ W)
    (hbox : ∀ x ∈ T, move x (box (R+1)) ⊆ W)
    (hg : Generated S (remain Y₀ Y T) (Magnetic.old (truth P) ∪
      (Magnetic.labels (White.labels L (remain Y₀ Y T)) A ∪ Magnetic.old (truth F₀))))
    (hS : ∀ x ∈ T, Disjoint S (move x (box (R+1)))) :
    let μ := volumeLaw β Λ 0 σ
    Comparison (Magnetic.localH μ X V) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (Bridge.tags Y₀ ∪ Bridge.tags Y)) A) (Magnetic.old (truth F₀)) G H p
      (e + (T.card * (Z/X) * (F * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))) *
        (N^ε * cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth W) + 1/N^k)) := by
  intro μ
  have h := cost hν hF hprice σ Y₀ Y hμ hΛ hj hw hp hl hl' hf ha hy₀ hy hy'
    hx hz hn hsmall hmass ht ht' hbox hg hS
  have hr := s.restore (Budget.Trial.Magnetic.submodular (hμ V (Subset.refl _)).window X)
    (Magnetic.old_disjoint (truth_read P (interrupted Y T))) hprob hprob'
  have hu := hr.weaken (add_le_add_right h e)
  rwa [labels_add,restore hy' ht'] at hu

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Restore
end
