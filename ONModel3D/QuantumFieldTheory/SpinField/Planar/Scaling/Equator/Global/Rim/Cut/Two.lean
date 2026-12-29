module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut.Port

/-! # A slit with a prescribed local buffer at each end -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Arm.Opening.Finite

/-- A port P contains the recorded end Y₁. H lies in the original
condition away from both records, and B lies outside all three pieces
of the slit problem. -/
structure Cap (Ω A C T Y₁ Y₂ P H B : Finset Site) : Prop where
  box : P ∪ H ∪ B ⊆ Ω
  ph : Disjoint P H
  pb : Disjoint P B
  hb : Disjoint H B
  apart : Disjoint A (P ∪ H ∪ B)
  inside : Y₁ ⊆ P
  outer : Disjoint (C ∪ T) B
  lower : H ⊆ C \ (Y₁ ∪ Y₂)

variable {Ω A T C W K₁ K₂ Y₁ Y₂ U : Finset Site} {R : Finset Site → Finset Site → ℝ}
variable {P₁ H₁ B₁ P₂ H₂ B₂ : Finset Site}

/-- With a common bound for the three separated terms, only the
two local four-entropy expressions survive. -/
theorem two {c : ℝ} (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hK : K₁ ⊆ C \ W) (hK₂ : K₂ = (C \ W) \ K₁)
    (hY₁ : Y₁ ⊆ C \ W) (hY₂ : Y₂ ⊆ C \ W) (hYY : Disjoint Y₁ Y₂) (hU : U ⊆ W)
    (h₀ : info R ∅ (A ∪ K₁) (T ∪ K₂) ≤ c)
    (h₁ : info R (Y₁ ∪ Y₂) (W \ U) (Ω \ (T ∪ C)) ≤ c)
    (h₂ : info R (Y₁ ∪ Y₂) U (A ∪ T ∪ ((C \ W) \ (Y₁ ∪ Y₂))) ≤ c)
    (hleft : Cap Ω A C T Y₁ Y₂ P₁ H₁ B₁)
    (hright : Cap Ω A C T Y₂ Y₁ P₂ H₂ B₂) :
    cmi (R ∅) A C T ≤ 3*c + fee (R ∅) P₁ H₁ B₁ + fee (R ∅) P₂ H₂ B₂ := by
  have hj (Y : Finset Site) : T ∪ (C \ Y) ⊆ Ω := union_subset hT (sdiff_subset.trans hC)
  have hd (Y : Finset Site) : Disjoint A (T ∪ (C \ Y)) :=
    disjoint_union_right.mpr ⟨hAT,hAC.mono_right sdiff_subset⟩
  have hb (Y : Finset Site) : T ∪ (C \ Y) ⊆ C ∪ T :=
    union_subset subset_union_right (sdiff_subset.trans subset_union_left)
  apply (estimate h hA hT hC hAT hAC hTC hW hK hK₂ hY₁ hY₂ hYY hU h₀ h₁ h₂).trans
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · refine port h hleft.box hleft.ph hleft.pb hleft.hb hA hleft.inside (hj _) hleft.apart
      ?_ (hleft.outer.mono_left (hb _)) (fun i hi => ?_) (hd _)
    · exact disjoint_union_right.mpr
        ⟨hTC.symm.mono_left (hY₁.trans sdiff_subset),disjoint_sdiff_self_right⟩
    obtain ⟨hiC,hiY⟩ := mem_sdiff.mp (hleft.lower hi)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hiC, fun hg => hiY (mem_union_left _ hg)⟩)
  refine port h hright.box hright.ph hright.pb hright.hb hA hright.inside (hj _) hright.apart
    ?_ (hright.outer.mono_left (hb _)) ?_ (hd _)
  · exact disjoint_union_right.mpr
      ⟨hTC.symm.mono_left (hY₂.trans sdiff_subset),
        disjoint_sdiff_self_right.mono_left subset_union_right⟩
  exact hright.lower.trans (by rw [union_comm Y₂ Y₁]; exact subset_union_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut
end
