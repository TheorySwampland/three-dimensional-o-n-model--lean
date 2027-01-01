module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Band
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the ordinate and the side of every half-plane
from the principal bearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

theorem direction (v : Sites g r) (hb : b ∈ Ioc (0:ℝ) (1/10^6)) (hz : inBand g r b z) :
    |ordinate g r z| ≤ |sin (bearing g r z)| ∧
    (0 < ordinate g r z ↔ 0 < sin (bearing g r z)) ∧
    ∀ s, z ∈ half g r s ↔ 0 < sin (s-bearing g r z) := by
  have hd := radial_range v hb hz
  have hp : 0 < ‖localPoint g r z‖ := (local_norm v z).trans_gt hd.1
  have hu : ‖localPoint g r z‖ ≤ 1 := (local_norm v z).trans_le hd.2
  have he : ordinate g r z = ‖localPoint g r z‖ * sin (bearing g r z) := by
    rw [ordinate_eq,bearing,Complex.norm_mul_sin_arg]
  rw [he,abs_mul,abs_of_pos hp,mul_pos_iff_of_pos_left hp]
  refine ⟨mul_le_of_le_one_left (abs_nonneg _) hu,Iff.rfl,fun s => ?_⟩
  have hh : sin s * (localPoint g r z).re - cos s * (localPoint g r z).im =
      ‖localPoint g r z‖ * sin (s-bearing g r z) := by
    rw [bearing,sin_sub,mul_sub,mul_left_comm _ (sin s),
      mul_left_comm _ (cos s),Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change 0 < sin s * (localPoint g r z).re - cos s * (localPoint g r z).im ↔ _
  rw [hh,mul_pos_iff_of_pos_left hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
