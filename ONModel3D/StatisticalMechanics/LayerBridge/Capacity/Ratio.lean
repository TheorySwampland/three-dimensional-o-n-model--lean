module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
import Mathlib.Tactic.Ring

/-! Alternating log partition differences of four choices of local
weights, ising-ii/center.md, lines 20–26 and 37–49. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

variable {α : Type*} [Add α] [Zero α] {X Y : α} {A B : ℝ}

theorem ratio_sub_le {P Q : α → ℝ} (h0 : |P 0 - Q 0| ≤ A)
    (h1 : |P (X+Y) - Q (X+Y)| ≤ A) (hX : |P X - Q X| ≤ A) (hY : |P Y - Q Y| ≤ A) :
    |ratio P X Y - ratio Q X Y| ≤ 4*A := by
  have he : ratio P X Y - ratio Q X Y =
      (P 0 - Q 0) + (P (X+Y) - Q (X+Y)) - (P X - Q X) - (P Y - Q Y) := by
    unfold ratio
    ring
  rw [he]
  have h := (abs_add_le _ _).trans (add_le_add h0 h1)
  have h' := (abs_sub _ _).trans (add_le_add h hX)
  exact ((abs_sub _ _).trans (add_le_add h' hY)).trans_eq (by ring)

theorem ratio_rectangle {P : α → ℝ → ℝ → ℝ} {l M : ℝ}
    (h0 : |P 0 0 0 + P 0 M M - P 0 l M - P 0 M l| ≤ A)
    (h1 : |P (X+Y) 0 0 + P (X+Y) M M - P (X+Y) l M - P (X+Y) M l| ≤ A)
    (hX : |P X 0 0 + P X M M - P X l M - P X M l| ≤ A)
    (hY : |P Y 0 0 + P Y M M - P Y l M - P Y M l| ≤ A)
    (hb : |ratio (fun W => P W M M) X Y| ≤ B)
    (hc : |ratio (fun W => P W l M) X Y| ≤ B)
    (hd : |ratio (fun W => P W M l) X Y| ≤ B) :
    |ratio (fun W => P W 0 0) X Y| ≤ 4*A + 3*B := by
  have he (W : α) : P W 0 0 - (P W l M + P W M l - P W M M) =
      P W 0 0 + P W M M - P W l M - P W M l := by ring
  let Q := fun W => P W l M + P W M l - P W M M
  have ha : |ratio (fun W => P W 0 0) X Y - ratio Q X Y| ≤ 4*A :=
    ratio_sub_le (by simpa only [Q,he] using h0) (by simpa only [Q,he] using h1)
      (by simpa only [Q,he] using hX) (by simpa only [Q,he] using hY)
  have hq : |ratio Q X Y| ≤ 3*B := by
    rw [show ratio Q X Y = ratio (fun W => P W l M) X Y + ratio (fun W => P W M l) X Y -
        ratio (fun W => P W M M) X Y by unfold ratio Q; ring]
    exact ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hc hd)) hb)).trans_eq (by ring)
  have h := (abs_add_le _ _).trans (add_le_add ha hq)
  rwa [sub_add_cancel] at h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
