module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Timing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal clock stays above every fixed initial time, even on
the innermost occupied shell. Only the number of lattice sites in
the hole is needed for this lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset Filter
open Contact (width)
open Speed (spacing error)

variable {t t₀ ξ σ : ℝ} {k m M : ℕ} {d : ℤ} {z : Site}

theorem shell_start (hm : 1000 * Real.exp t₀ + 1 ≤ m)
    (hz : z ∈ offsets (spacing t) m M d) :
    t₀ ≤ t + d + Real.log (1/1000) := by
  have h : 1 ≤ m :=
    (Nat.one_le_cast (α := ℝ)).mp (by linarith only [hm,Real.exp_pos t₀])
  have hu : (↑(m-1:ℕ):ℝ) < ‖z‖ :=
    lt_of_not_ge (mt mem_box_norm.mpr (mem_sdiff.mp (mem_offsets.mp hz).1).2)
  rw [Nat.cast_sub h,Nat.cast_one] at hu
  have he : 1000 * Real.exp t₀ ≤ ‖z‖ := by linarith only [hu,hm]
  apply Real.exp_le_exp.mp
  apply le_of_mul_le_mul_left _ (spacing t).property
  rw [Even.Uniform.scale]
  linarith only [mul_le_mul_of_nonneg_left he (spacing t).property.le,(offset_bounds hz).1]

theorem shell_shift (hk : k ∈ levels (spacing t) m M) :
    |t + (unpack k).1 + Real.log (1/1000) - t| ≤
      (k:ℝ)*interval + (1 + |Real.log (1/1000)|) := by
  rw [show t + (unpack k).1 + Real.log (1/1000) - t =
      ((unpack k).1:ℝ) + Real.log (1/1000) by ring,← add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (shift hk).1 le_rfl)

theorem eventually_shifted (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (t₀ : ℝ) :
    ∀ᶠ t : ℝ in atTop,
      ∀ k ∈ levels (spacing t) (width ξ (2*σ) t) (horizon (spacing t) (error ξ t ^ σ)),
        t₀ ≤ t + (unpack k).1 + Real.log (1/1000) ∧
        |t + (unpack k).1 + Real.log (1/1000) - t| ≤
          (k:ℝ)*interval + (1 + |Real.log (1/1000)|) := by
  filter_upwards [(Contact.tendsto_width hξ hξ₁
    (by positivity : 0 < 2*σ)).eventually_ge_atTop ⌈1000 * Real.exp t₀ + 1⌉₊] with t ht k hk
  obtain ⟨z,hz⟩ := occupied hk
  exact ⟨shell_start ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht)) hz,shell_shift hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
