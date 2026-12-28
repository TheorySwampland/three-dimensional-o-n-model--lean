module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore.Cost

/-! Restore the temporarily removed Gaussian reports in the local
trial comparison. Their charge is relative to the information of
the whole candidate region under the original white panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Substitute
open Magnetic (Entry old localH labels)
open Bridge (tags)
open NonGaussian (betaChi boxSum)
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {V Λ W T S J P L F₀ : Finset Site}
    {A : Finset Magnetic.Tag} {G H : Finset Entry}
    {F ε X Z N p e : ℝ} {k R : ℕ}

theorem relative (hν : IsFreeBoundaryState betaChi ν) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound ν ε k F) (σ : SpinConfiguration 2) (Y₀ Y : Panel)
    (s : Comparison (localH (volumeLaw betaChi Λ 0 σ) X V) (old (truth P))
      (labels (White.labels L (remain Y₀ Y T)) A) (old (truth F₀)) G H p e)
    (hμ : InRegion betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hj : J ⊆ V) (hw : W ⊆ V) (hp : P ⊆ V)
    (hl : J ⊆ L) (hl' : L ⊆ J ∪ W) (hf : F₀ ⊆ W) (ha : ∀ j ∈ A, j.2.1 ⊆ W)
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hn : 1 ≤ N) (hsmall : 2*Z/X ≤ 1 / boxSum ν R)
    (hprob : 0 ≤ p) (hprob' : p ≤ 1) (ht : Disjoint P W) (ht' : T ⊆ W)
    (hbox : ∀ x ∈ T, move x (box (R+1)) ⊆ W)
    (hg : Generated S (remain Y₀ Y T) (old (truth P) ∪
      (labels (White.labels L (remain Y₀ Y T)) A ∪ old (truth F₀))))
    (hS : ∀ x ∈ T, Disjoint S (move x (box (R+1)))) :
    let μ := volumeLaw betaChi Λ 0 σ
    Comparison (localH μ X V) (old (truth P))
      (labels (White.labels L (tags Y₀ ∪ tags Y)) A) (old (truth F₀)) G H p
      (e + (T.card * (Z/X) * (F * (boxSum ν R / ((R:ℝ)+1)^3))) *
        (N^ε * cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth W) + 1/N^k)) := by
  intro μ
  have h := cost hν hF hprice σ Y₀ Y hμ hΛ hj hw hp hl hl' hf ha hy₀ hy hy'
    hx hz hn hsmall ht ht' hbox hg hS
  have hr := s.restore (Magnetic.submodular (hμ V (Subset.refl _)).window X)
    (Magnetic.old_disjoint (truth_read P (interrupted Y T))) hprob hprob'
  have hu := hr.weaken (add_le_add_right h e)
  rwa [labels_add,restore hy' ht'] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore
