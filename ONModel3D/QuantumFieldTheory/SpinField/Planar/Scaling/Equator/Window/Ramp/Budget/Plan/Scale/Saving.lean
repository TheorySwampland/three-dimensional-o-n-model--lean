module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Height
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The completed magnetic reading can use a quarter of the prescribed
one-step budget. All constants in the single-window estimates may be
fixed after the choice of the mesh, before taking the large ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale Filter
open Trial.Magnetic (Tag)
open scoped ENNReal

def magneticConstant (α C : ℝ) (J : ℕ) :=
  1 + 512000 * (1 + 18/epsilon α) * J * C

theorem eventually_magnetic {α : ℝ} (ha : 0 < α) (C B : ℝ) (J : ℕ) :
    ∀ᶠ N : ℝ in Filter.atTop, 4 * B * magneticConstant α C J ≤ N^(epsilon α/4) :=
  (tendsto_rpow_atTop (div_pos (epsilon_pos ha) (by norm_num))).eventually_ge_atTop _

namespace MagneticPrice

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site} {B Z C κ : ℝ}

include p

theorem cost (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hF : F ∅ = 0) (hB : 0 ≤ B) (hZ : 1 ≤ Z) (he : E ≤ B / N^4) (ha : A ≤ B * Z) :
    F ∅ + (t.B U).card * E + 512000 * A *
      ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) ≤
        B * magneticConstant t.α t.C t.J * N^(-epsilon t.α/2) * Z := by
  have hp := t.size.base
  have hC := t.resolution.growth.constant_pos
  have hs := epsilon_pos t.stop.pos
  have h₁ : ((t.B U).card:ℝ) * E ≤ B * Z * N^(-epsilon t.α/2) := by
    refine (mul_le_mul (t.block_cube hu hn) he p.error (by positivity)).trans ?_
    rw [show N^3 * (B / N^4) = B * N^(-(1:ℝ)) by
      rw [Real.rpow_neg_one]; field_simp]
    exact mul_le_mul (le_mul_of_one_le_right hB hZ) (Real.rpow_le_rpow_of_exponent_le
      t.size.one (by linarith only [epsilon_le t.stop.pos t.stop.small,t.stop.small]))
      (by positivity) (mul_nonneg hB (zero_le_one.trans hZ))
  rw [hF,zero_add]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 512000))
    (by positivity))).trans_eq ?_
  unfold magneticConstant
  ring

theorem paid (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hF : F ∅ = 0) (hB : 0 ≤ B) (hZ : 1 ≤ Z) (he : E ≤ B / N^4) (ha : A ≤ B * Z)
    (hc : 1 ≤ C) (hk : 8 * κ ≤ epsilon t.α)
    (hr : 4 * B * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4)) :
    F ∅ + (t.B U).card * E + 512000 * A *
      ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) ≤ C / (N^κ)^2 * Z / 4 := by
  have hp := t.size.base
  refine (p.cost hu hn hF hB hZ he ha).trans ?_
  rw [le_div_iff₀ (by norm_num),mul_right_comm _ Z]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hZ)
  rw [mul_comm _ (4:ℝ),← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  rw [← Real.rpow_add hp,le_div_iff₀' (by positivity)]
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact (Real.rpow_le_one_of_one_le_of_nonpos t.size.one (by push_cast; linarith only [hk])).trans hc

end MagneticPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
