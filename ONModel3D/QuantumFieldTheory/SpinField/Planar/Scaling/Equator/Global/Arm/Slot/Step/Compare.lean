module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Enlarging an observed set within the two buffers

Paying for a larger band is allowed when its extra sites come
from the original two buffers. The argument concerns actual lattice
entropies and does not require a sign assumption on each one-sided
increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {X Y H G J K : Set ℂ}

theorem append (S : Finset Sweep.Site → ℝ) (X Y H G : Set ℂ) :
    price S (X ∪ Y) H G = price S X H (G ∪ Y) + price S Y (H ∪ X) G := by
  unfold price
  rw [show X ∪ (G ∪ Y) = (X ∪ Y) ∪ G by grind,
    show Y ∪ (H ∪ X) = (X ∪ Y) ∪ H by grind,
    union_comm H X,union_comm Y G]
  ring

theorem union_le (hs : Submodular S) (hx : Sweep.Window X) (hy : Sweep.Window Y)
    (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hd : Disjoint X Y) (ha : Disjoint (X ∪ Y) H) (hb : Disjoint (X ∪ Y) G) :
    price S (X ∪ Y) H G ≤ price S X H G + price S Y H G := by
  rw [append]
  exact add_le_add (add_le_add le_rfl
    (forward hs hx hg (hg.union hy) subset_union_left
      (disjoint_union_right.mpr ⟨hb.mono_left subset_union_left,hd⟩)))
    (add_le_add (forward hs hy hh (hh.union hx) subset_union_left
      (disjoint_union_right.mpr ⟨ha.mono_left subset_union_right,hd.symm⟩)) le_rfl)

theorem compare (hs : Submodular S) (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hy : Sweep.Window Y) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hj : Sweep.Window J) (hk : Sweep.Window K)
    (ha : Disjoint X H) (hb : Disjoint X G) (hc : Disjoint H G)
    (hd : Disjoint Y J) (hf : Disjoint Y K)
    (hxy : X ⊆ Y) (hcvr : Y ⊆ X ∪ H ∪ G) (hjh : J ⊆ H) (hkg : K ⊆ G) :
    price S X H G ≤ price S Y J K := by
  have h₁ := forward hs hx (hj.union (hy.inter hh)) hh
    (union_subset hjh inter_subset_right) ha
  have h₂ := forward hs hx (hk.union (hy.inter hg)) hg
    (union_subset hkg inter_subset_right) hb
  have h₃ := nonneg he (hy.inter hh) hj (hk.union (hx.union (hy.inter hg)))
    (by grind) (by grind)
  have h₄ := nonneg he (hy.inter hg) ((hj.union (hy.inter hh)).union hx) hk
    (by grind) (by grind)
  have h₅ : price S Y J K = price S (Y ∩ H) J (K ∪ (X ∪ (Y ∩ G))) +
      (price S X (J ∪ (Y ∩ H)) (K ∪ (Y ∩ G)) +
        price S (Y ∩ G) (J ∪ (Y ∩ H) ∪ X) K) := by
    rw [← append,← append,show (Y ∩ H) ∪ (X ∪ Y ∩ G) = Y by grind]
  rw [h₅]
  have h₆ : price S X H G ≤ price S X (J ∪ (Y ∩ H)) (K ∪ (Y ∩ G)) :=
    add_le_add h₁ h₂
  linarith only [h₃,h₄,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
