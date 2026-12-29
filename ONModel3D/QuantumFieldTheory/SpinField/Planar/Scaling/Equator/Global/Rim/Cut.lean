module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut.Finite
import Mathlib.Tactic.Linarith

/-! # Two endpoint costs on bounded regions

Duality in the unmeasured pure volume allows both endpoint terms
to use finite conditions independent of the outer box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset

variable {Ω A T C W K₁ K₂ Y₁ Y₂ U : Finset Site} {R : Finset Site → Finset Site → ℝ}

theorem estimate {c : ℝ} (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hK : K₁ ⊆ C \ W) (hK₂ : K₂ = (C \ W) \ K₁)
    (hY₁ : Y₁ ⊆ C \ W) (hY₂ : Y₂ ⊆ C \ W) (hYY : Disjoint Y₁ Y₂) (hU : U ⊆ W)
    (h₀ : info R ∅ (A ∪ K₁) (T ∪ K₂) ≤ c)
    (h₁ : info R (Y₁ ∪ Y₂) (W \ U) (Ω \ (T ∪ C)) ≤ c)
    (h₂ : info R (Y₁ ∪ Y₂) U (A ∪ T ∪ ((C \ W) \ (Y₁ ∪ Y₂))) ≤ c) :
    cmi (R ∅) A C T ≤ 3*c + cmi (R ∅) A (T ∪ (C \ Y₁)) Y₁ +
      cmi (R ∅) A (T ∪ (C \ (Y₁ ∪ Y₂))) Y₂ := by
  let X := Ω \ (A ∪ T ∪ C)
  have hp : PureOn (R ∅) Ω := by simpa using h.pure ∅ (empty_subset Ω)
  have hd : cmi (R ∅) A X Y₁ = cmi (R ∅) A (T ∪ (C \ Y₁)) Y₁ := by
    apply hp.cmi_dual
    all_goals grind [Finset.disjoint_left]
  have he : cmi (R ∅) A (X ∪ Y₁) Y₂ = cmi (R ∅) A (T ∪ (C \ (Y₁ ∪ Y₂))) Y₂ := by
    apply hp.cmi_dual
    all_goals grind [Finset.disjoint_left]
  have hx : X ∪ A = Ω \ (T ∪ C) := by unfold X; grind [Finset.disjoint_left]
  have hb := bound h hA hT hC hAT hAC hTC hW hK hK₂ hY₁ hY₂ hU (X := X) rfl
  rw [hd, he, hx] at hb
  linarith only [hb, h₀, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut
end
