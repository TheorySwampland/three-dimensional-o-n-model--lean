module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Slab
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.Tactic.Ring

/-! Area and volume estimates for thickened layers, os/vector/bridge.md,
lines 40–44 and 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open LayerChain

variable (k : Fin 3) (t : ℤ) {w L : ℕ}

theorem slab_le (hw : w ≤ L) :
    (slab k L t w).card ≤ 4 * (2*w+1) * (face k L).card := by
  rw [slab_card, face_card]
  calc
    _ ≤ (2*w+1) * (2*(2*L+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

theorem shell_card (L w : ℕ) :
    (shell k L t w).card = 2*(2*(L+w)+3)^2 + 8*(2*w+1)*(L+w+1) := by
  rw [shell, Finset.card_sdiff_of_subset (slab_mono k L t (Nat.le_succ w)),
    slab_card, slab_card]
  rw [show (2*(w+1)+1)*(2*(L+(w+1))+1)^2 =
    (2*w+1)*(2*(L+w)+1)^2 + (2*(2*(L+w)+3)^2 + 8*(2*w+1)*(L+w+1)) by ring,
    Nat.add_sub_cancel_left]

theorem shell_le (hw : w ≤ L) :
    (shell k L t w).card ≤ 64 * (face k L).card := by
  rw [shell_card, face_card]
  calc
    _ ≤ 2*(3*(2*L+1))^2 + 8*(2*L+1)*(2*L+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.mul_le_mul (by omega) (by omega))
    _ = 26*(2*L+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem incident_le (A : Finset Site) : (incidentBonds A).card ≤ 6 * A.card :=
  PhaseDiagram.XY.Current.Label.card_incident_le A

theorem incident_slab_le (hw : w ≤ L) :
    (incidentBonds (slab k L t w)).card ≤ 24 * (2*w+1) * (face k L).card :=
  (incident_le _).trans ((Nat.mul_le_mul_left 6 (slab_le k t hw)).trans_eq (by ring))

theorem incident_slab_le_of_pos (hw : w ≤ L) (hp : 1 ≤ w) :
    (incidentBonds (slab k L t w)).card ≤ 72 * w * (face k L).card :=
  (incident_slab_le k t hw).trans (Nat.mul_le_mul_right _ (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
