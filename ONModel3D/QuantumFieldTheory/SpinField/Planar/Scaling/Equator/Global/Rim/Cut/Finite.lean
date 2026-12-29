module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Finite
import UniqueCFT.Entropy.Half.Bridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A slit with two measured ends

The outer condition is the complement in the same finite pure box.
The two estimates after measurement use a single joint record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Arm.Opening.Finite

variable {Ω A T C W K₁ K₂ Y₁ Y₂ U X : Finset Site} {R : Finset Site → Finset Site → ℝ}

private theorem slit {S : Finset Site → ℝ} (h : Submodular S)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hK : K₁ ⊆ C \ W) (hK₂ : K₂ = (C \ W) \ K₁) :
    cmi S A C T ≤ cmi S (A ∪ K₁) ∅ (T ∪ K₂) + cmi S A (T ∪ (C \ W)) W := by
  have hs := Half.move_condition h (show A ⊆ A ∪ K₁ from subset_union_left)
    (D := K₂) (C := T) (by grind [Finset.disjoint_left]) (by grind [Finset.disjoint_left])
  rw [show (A ∪ K₁) \ A ∪ K₂ = C \ W by grind [Finset.disjoint_left], union_comm K₂ T] at hs
  have hw := h.cmi_le_chain (A := A) (B := C \ W) (C := W) (D := T)
    (by grind [Finset.disjoint_left])
  rw [sdiff_union_of_subset hW, union_comm W T, cmi_chain, union_comm (C \ W) T] at hw
  exact hw.trans (add_le_add hs le_rfl)

/-- The conditional information in a pure volume is the sum of two
increments, one on each side of the cut. -/
private theorem two_sides {S : Finset Site → ℝ} {H : Finset Site} (hp : PureOn S Ω)
    (hA : A ⊆ Ω) (hX : X ⊆ Ω)
    (hW : W ⊆ Ω \ (A ∪ X)) (hH : H = Ω \ (A ∪ X ∪ W)) :
    cmi S A X W = fee S W H X := by
  have ht : S (W ∪ H) = S (A ∪ X) :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  have hu : S H = S (A ∪ X ∪ W) :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  rw [fee, ht, hu, union_comm W X, cmi]
  ring

private theorem read {Y : Finset Site} (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hY : Y ⊆ C \ W) (hU : U ⊆ W) (hX : X = Ω \ (A ∪ T ∪ C)) :
    cmi (R ∅) A X W ≤ cmi (R ∅) A X Y +
      (info R Y (W \ U) (X ∪ A) + info R Y U (A ∪ T ∪ ((C \ W) \ Y))) := by
  let H := T ∪ ((C \ W) \ Y)
  have hp : PureOn (R ∅) Ω := by simpa using h.pure ∅ (empty_subset Ω)
  have hv : X ⊆ Ω := hX ▸ sdiff_subset
  rw [two_sides hp hA hv (W := W) (by grind [Finset.disjoint_left])
      (H := H ∪ Y) (by unfold H; ext; grind [Finset.disjoint_left]),
    two_sides hp hA hv (W := Y) (by grind [Finset.disjoint_left])
      (H := W ∪ H) (by unfold H; ext; grind [Finset.disjoint_left])]
  have hy : Y ⊆ Ω := hY.trans (sdiff_subset.trans hC)
  have hh : H ⊆ Ω \ Y := by unfold H; grind [Finset.disjoint_left]
  have hx : X ⊆ Ω \ Y := by grind
  have hu : U ∪ (W \ U) = W := union_sdiff_of_subset hU
  have hw : U ∪ (W \ U) ⊆ Ω \ Y := by rw [hu]; grind
  have hd : Disjoint (U ∪ (W \ U)) (H ∪ X) := by
    rw [hu]
    unfold H
    grind [Finset.disjoint_left]
  have ha := compare h hy hh hx hw hd (by unfold H; grind [Finset.disjoint_left])
  have hb := separate h hy hh hx hw hd disjoint_sdiff_self_right
  rw [hu] at ha hb
  rw [show (Ω \ Y) \ (W ∪ X) = A ∪ T ∪ ((C \ W) \ Y) by grind [Finset.disjoint_left],
      show (Ω \ Y) \ (W ∪ H) = X ∪ A by unfold H; grind [Finset.disjoint_left],
      add_comm] at hb
  exact ha.trans (add_le_add le_rfl hb)

/-- Cut the condition C into two wings and a slit W. The tips Y₁ and
Y₂ are recorded together. The conditional information at the tips
is left in the original, unmeasured ensemble. -/
theorem bound (h : Law Ω R)
    (hA : A ⊆ Ω) (hT : T ⊆ Ω) (hC : C ⊆ Ω)
    (hAT : Disjoint A T) (hAC : Disjoint A C) (hTC : Disjoint T C)
    (hW : W ⊆ C) (hK : K₁ ⊆ C \ W) (hK₂ : K₂ = (C \ W) \ K₁)
    (hY₁ : Y₁ ⊆ C \ W) (hY₂ : Y₂ ⊆ C \ W) (hU : U ⊆ W)
    (hX : X = Ω \ (A ∪ T ∪ C)) :
    cmi (R ∅) A C T ≤ info R ∅ (A ∪ K₁) (T ∪ K₂) +
      (cmi (R ∅) A X Y₁ + cmi (R ∅) A (X ∪ Y₁) Y₂ +
        info R (Y₁ ∪ Y₂) (W \ U) (X ∪ A) +
        info R (Y₁ ∪ Y₂) U (A ∪ T ∪ ((C \ W) \ (Y₁ ∪ Y₂)))) := by
  have hp : PureOn (R ∅) Ω := by simpa using h.pure ∅ (empty_subset Ω)
  have hu := slit (h.submodular _ (empty_subset Ω)) hAT hAC hTC hW hK hK₂
  have hd : cmi (R ∅) A (T ∪ (C \ W)) W = cmi (R ∅) A X W := by
    apply hp.cmi_dual
    all_goals first | rw [disjoint_left]; grind [Finset.disjoint_left] | ext; grind
  rw [hd] at hu
  have hb := read h hA hT hC hAT hAC hTC hW (union_subset hY₁ hY₂) hU hX
  rw [cmi_chain, ← add_assoc] at hb
  exact hu.trans (add_le_add le_rfl hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Cut
end
