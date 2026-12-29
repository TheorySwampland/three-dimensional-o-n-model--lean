module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

/-! Select both panels from any two finite separating covers with the
same true plane record. Their containing region is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Filter Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian Scaling.Equator.Window
open Recovery.Block.Screen (region Separates)
open Ramp (Panel truth truth_disjoint)

theorem pair_of_covers {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop,
      ∀ {T U Z A B D₁ D₂ V : Finset Site}, T.card ≤ m → U.card ≤ m →
      Separates T r A B D₁ → Separates U r A (region T (2*r)) D₂ →
      Rectangular T r Z → Rectangular U r Z →
      region T (2*r) ⊆ V → region U (2*r) ⊆ V →
      let E := (Ramp.White.table hν (boxSum ν r)).H
      ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
        cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
        cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
  obtain ⟨H,hH,h⟩ := free hν m ε hε
  refine ⟨H,hH,?_⟩
  filter_upwards [h] with r hg
  intro T U Z A B D₁ D₂ V hT hU hsep hsep' hTrect hUrect hTsub hUsub E
  obtain ⟨Y,hY,hc⟩ := hg T hT Z hTrect
  obtain ⟨W,hW,hc'⟩ := hg U hU Z hUrect
  have hd : Disjoint (region T (2*r)) A := by
    rcases hsep'.2.2 with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact (hq.mono_left hp).symm
    exact hq.mono_left hp
  have hsmall : cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
    apply le_trans _ (hc' A (region T (2*r)) D₂ hsep')
    exact (Ramp.White.table hν (boxSum ν r)).ssa.cmi_mono
      (image_subset_image hY.1) (Subset.refl _) (truth_disjoint hd)
  exact ⟨Y,W,⟨hY.1.trans hTsub,hY.2⟩,⟨hW.1.trans hUsub,hW.2⟩,
    (hsep'.2.1.mono hW.1 hY.1).symm,hc A B D₁ hsep,hsmall⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
