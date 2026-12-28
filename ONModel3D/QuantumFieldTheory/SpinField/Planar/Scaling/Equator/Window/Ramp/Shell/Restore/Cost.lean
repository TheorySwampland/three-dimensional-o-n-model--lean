module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore.Curtain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity

/-! Relative restoration on one panel. The enclosing wall is
a private observation after the full set of candidate spins, even
with the new true observation added to the history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Magnetic (old localH labels)
open Bridge (tags)
open NonGaussian (betaChi boxSum)
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {U Λ W T S J P L B : Finset Site}
    {A : Finset Magnetic.Tag} {D : Finset White.Tag} {Y₀ Y : Panel}
    {F ε X Z N : ℝ} {k R : ℕ}

theorem generated (h : Generated S D
    (old (truth P) ∪ (labels (White.labels L D) A ∪ old (truth B)))) :
    P ∪ (L ∪ B) ⊆ S ∧ ∀ j ∈ A, j.2.1 ⊆ S := by
  rw [union_comm _ (old (truth B)),Magnetic.truth_record,Magnetic.truth_record] at h
  have hl := h.1
  have ha := h.2.2
  rw [Magnetic.labels_left] at hl
  rw [Magnetic.labels_right] at ha
  rw [union_comm P]
  exact ⟨fun x hx => hl (mem_toLeft.mpr (mem_union_left _ ((mem_truth _ _).mpr hx))),ha⟩

theorem cost (hν : IsFreeBoundaryState betaChi ν) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound ν ε k F) (σ : SpinConfiguration 2) (Y₀ Y : Panel)
    (hμ : InRegion betaChi U (volumeLaw betaChi Λ 0 σ)) (hΛ : U ⊆ Λ)
    (hj : J ⊆ U) (hw : W ⊆ U) (hp : P ⊆ U)
    (hl : J ⊆ L) (hl' : L ⊆ J ∪ W) (hf : B ⊆ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hy₀ : Y₀.Fits U Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hn : 1 ≤ N) (hsmall : 2*Z/X ≤ 1 / boxSum ν R)
    (ht : Disjoint P W) (ht' : T ⊆ W) (hbox : ∀ x ∈ T, move x (box (R+1)) ⊆ W)
    (hg : Generated S (remain Y₀ Y T) (old (truth P) ∪
      (labels (White.labels L (remain Y₀ Y T)) A ∪ old (truth B))))
    (hS : ∀ x ∈ T, Disjoint S (move x (box (R+1)))) :
    let μ := volumeLaw betaChi Λ 0 σ
    cmi (localH μ X U) (old (truth P))
      (labels (White.labels L (remain Y₀ Y T)) A ∪ old (truth B))
      (old (interrupted Y T).read) ≤
    (T.card * (Z/X) * (F * (boxSum ν R / ((R:ℝ)+1)^3))) *
      (N^ε * cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W) + 1/N^k) := by
  intro μ
  have hr := (hμ U (Subset.refl _)).window
  let J₀ := cmi (Shell.H μ X U) (truth P) (truth J ∪ Y₀.read) (truth W)
  have hj₀ : 0 ≤ J₀ := (Shell.submodular hr X).cmi_nonneg_of_disjoint (truth_disjoint ht)
  have hk := (generated hg)
  have hu := union_subset (hl'.trans (union_subset hj hw)) (hf.trans hw)
  have hs : (interrupted Y T).support ⊆ T := inter_subset_right
  have hv : Z/X ≤ 1 / boxSum ν R := (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hz one_le_two) hx.le).trans hsmall
  have hd := retained_inside hw hy₀ hy T
  rw [union_comm _ (old (truth B)),Magnetic.truth_record]
  have hscale := NonGaussian.Threshold.boxSum_pos hν R
  have ht₀ := zero_lt_one.trans_le hn
  refine (hprice σ (interrupted Y T) hμ hΛ hu hp hd (fun j h => (ha j h).trans hw)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore
