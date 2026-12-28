module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Law
public import UniqueCFT.Entropy.Partition.Measurement
import Mathlib.Tactic.Linarith

/-! # A single prior measurement at both ends of the slit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Finite

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset

variable {U X H G Y B T : Finset Site} {R : Finset Site → Finset Site → ℝ}

def fee (S : Finset Site → ℝ) (X H G : Finset Site) :=
  S (X ∪ H) - S H + (S (X ∪ G) - S G)

/-- Before recording Y, an increment can be compared to its value in the
conditional ensemble by moving the entropy loss to the opposite side. -/
theorem move (h : Law U R) (hy : Y ⊆ U) (hh : H ⊆ U \ Y)
    (hx : X ⊆ (U \ Y) \ H) :
    R ∅ X - R ∅ (Y ∪ H) ≤ R Y X - R Y H := by
  have ht := h.gain_mono (empty_subset U) (show Y ⊆ U \ ∅ by simpa)
    hx (show (U \ Y) \ H ⊆ U \ (∅ ∪ Y) by simp)
  simp only [empty_union] at ht
  have hp := h.pure ∅ (empty_subset U) (Y ∪ H) ((U \ Y) \ H) (by grind [Finset.disjoint_left])
    (by ext; grind)
  have hq := h.pure _ hy H _ disjoint_sdiff_self_right (union_sdiff_of_subset hh)
  linarith only [ht,hp,hq]

theorem compare (h : Law U R) (hy : Y ⊆ U) (hh : H ⊆ U \ Y)
    (hg : G ⊆ U \ Y) (hx : X ⊆ U \ Y) (ha : Disjoint X (H ∪ G))
    (hp : Disjoint H G) :
    fee (R ∅) X (H ∪ Y) G ≤ fee (R ∅) Y (X ∪ H) G + fee (R Y) X H G := by
  have h₁ := move h hy hh (show X ∪ G ⊆ (U \ Y) \ H by grind [Finset.disjoint_left])
  have h₂ := move h hy hg (show X ∪ H ⊆ (U \ Y) \ G by grind [Finset.disjoint_left])
  unfold fee
  rw [show X ∪ (H ∪ Y) = Y ∪ (X ∪ H) by ac_rfl,union_comm H Y]
  linarith only [h₁,h₂]

theorem complement (h : Law U R) (hy : Y ⊆ U) (hb : B ⊆ U \ Y)
    (hx : X ⊆ U \ Y) (hd : Disjoint B X) :
    info R Y B ((U \ Y) \ (B ∪ X)) = R Y B + R Y (B ∪ X) - R Y X := by
  have hp := h.pure _ hy (B ∪ X) _ disjoint_sdiff_self_right
    (union_sdiff_of_subset (union_subset hb hx))
  have hq := h.pure _ hy X _ disjoint_sdiff_self_right (union_sdiff_of_subset hx)
  rw [h.info_eq hy,← hp,show B ∪ ((U \ Y) \ (B ∪ X)) = (U \ Y) \ X by
    grind [Finset.disjoint_left],← hq]

theorem separate (h : Law U R) (hy : Y ⊆ U) (hh : H ⊆ U \ Y)
    (hg : G ⊆ U \ Y) (hx : B ∪ T ⊆ U \ Y) (ha : Disjoint (B ∪ T) (H ∪ G))
    (hd : Disjoint B T) :
    fee (R Y) (B ∪ T) H G ≤
      info R Y B ((U \ Y) \ ((B ∪ T) ∪ G)) +
      info R Y T ((U \ Y) \ ((B ∪ T) ∪ H)) := by
  have h₁ := complement h hy (subset_union_left.trans hx)
    (union_subset (subset_union_right.trans hx) hg) (by grind [Finset.disjoint_left])
  have h₂ := complement h hy (subset_union_right.trans hx)
    (union_subset (subset_union_left.trans hx) hh) (by grind [Finset.disjoint_left])
  rw [← union_assoc] at h₁
  rw [← union_assoc,union_comm T B] at h₂
  have h₃ := h.submodular _ hy B H
  have h₄ := h.submodular _ hy T G
  rw [show B ∩ H = ∅ by grind [Finset.disjoint_left],h.empty _ hy] at h₃
  rw [show T ∩ G = ∅ by grind [Finset.disjoint_left],h.empty _ hy] at h₄
  unfold fee
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Finite
end
