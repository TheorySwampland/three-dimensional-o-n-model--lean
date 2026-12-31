module

public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Poincare
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Cover
public import ONModel3D.StatisticalMechanics.Cylinder.Spread.Cutoff
import Mathlib.Tactic

/-! Centering before extending a periodic test pays for the gradient of
the cutoff by the Poincaré inequality. The cost depends only on the aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset
open High (Torus)
open Selected (Size)
open FixedCenter.Large.Spectrum (step)

variable {L a b d : ℕ+} {P : ℕ}

def centered (x : Torus a b d) (F : Torus a b d → ℝ) (z : Site) : ℝ :=
  F (x + High.box a b d z) - (∑ y, F y) / Fintype.card (Torus a b d)

def factor (P : ℕ) : ℝ := 512 * (2 + 60 * (P:ℝ)^2)

theorem factor_pos (P : ℕ) : 0 < factor P := by unfold factor; positivity

theorem extension (hs : Size P L a b d) (x : Torus a b d) (F : Torus a b d → ℝ) :
    (∑ z ∈ box (3*L.val), ∑ i : Fin 3,
      (cutoff L (centered x F) z - cutoff L (centered x F) (z + Pi.single i 1))^2) ≤
      factor P * energy F := by
  have hd : (∑ z ∈ box (3*L.val), ∑ i : Fin 3,
      (centered x F z - centered x F (z + Pi.single i 1))^2) ≤ 512 * energy F := by
    simp only [centered,map_add,← add_assoc,sub_sub_sub_cancel_right,energy_sum]
    exact cover hs (fun y => ∑ i : Fin 3, (F y - F (y + step (High.box a b d) i))^2)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) x
  have hv : (∑ z ∈ box (3*L.val), centered x F z ^ 2) ≤
      512 * (10 * (P:ℝ)^2 * (L.val:ℝ)^2 * energy F) :=
    (cover hs (fun y => (F y - (∑ w, F w) / Fintype.card (Torus a b d))^2)
      (fun _ => sq_nonneg _) x).trans (mul_le_mul_of_nonneg_left (poincare hs F) (by norm_num))
  refine (cutoff_cost L (centered x F)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
      (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_)
  have hL : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  unfold factor
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
end
