module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Finite
import Mathlib.Tactic.Linarith

/-! # A local two-sided charge at a straight endpoint

The test Y occupies only part of the port P. Part of P may belong
to the original conditioning region. Read that part on the test
side before shortening the two buffers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Arm.Opening.Finite

variable {Ω A P H B J Y : Finset Site} {R : Finset Site → Finset Site → ℝ}

private theorem shorten {S : Finset Site → ℝ} (hs : Submodular S)
    (hp : Disjoint P J) (hh : H ⊆ J) :
    S (P ∪ J) - S J ≤ S (P ∪ H) - S H := by
  have hl := hs (P ∪ H) J
  rw [union_assoc, union_eq_right.mpr hh, union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp hp, empty_union, inter_eq_left.mpr hh] at hl
  linarith only [hl]

/-- The two buffer sets H and B can be chosen strictly inside the
conditioning regions on opposite sides of the tested port. -/
theorem port (h : Law Ω R) (hΩ : P ∪ H ∪ B ⊆ Ω)
    (hPH : Disjoint P H) (hPB : Disjoint P B) (_hHB : Disjoint H B)
    (hA : A ⊆ Ω) (hY : Y ⊆ P) (hJ : J ⊆ Ω) (hAP : Disjoint A (P ∪ H ∪ B))
    (hYJ : Disjoint Y J) (hJB : Disjoint J B) (hH : H ⊆ J) (hAJ : Disjoint A J) :
    cmi (R ∅) A J Y ≤ fee (R ∅) P H B := by
  have hs := h.submodular ∅ (empty_subset Ω)
  have hp : PureOn (R ∅) Ω := by simpa using h.pure ∅ (empty_subset Ω)
  let L := J \ P
  let G := Ω \ (A ∪ L ∪ P)
  have hl : H ⊆ L := subset_sdiff.mpr ⟨hH,hPH.symm⟩
  have hg : B ⊆ G := by unfold G L; grind [Finset.disjoint_left]
  have ht := hs.cmi_le_chain (A := A) (B := L) (C := J ∩ P) (D := Y)
    (by grind [Finset.disjoint_left])
  rw [show L ∪ J ∩ P = J by unfold L; grind] at ht
  have hy : Y ⊆ P \ J := subset_sdiff.mpr ⟨hY,hYJ⟩
  refine ht.trans ((hs.cmi_mono (Subset.refl A)
    (union_subset inter_subset_right (hy.trans sdiff_subset))
    (show Disjoint A P from hAP.mono_right (subset_union_left.trans subset_union_left))).trans ?_)
  have hd : R ∅ (A ∪ L) = R ∅ (P ∪ G) :=
    hp _ _ (by unfold G L; grind [Finset.disjoint_left]) (by unfold G L; ext; grind)
  have he : R ∅ (A ∪ L ∪ P) = R ∅ G :=
    hp _ _ disjoint_sdiff_self_right (union_sdiff_of_subset (by unfold L; grind))
  rw [cmi, hd, he, union_comm L P, fee]
  have h₁ := shorten hs (P := P) disjoint_sdiff_self_right hl
  have h₂ := shorten hs (P := P) (J := G) (by unfold G; grind [Finset.disjoint_left]) hg
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut
end
