module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Time
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Asymptotics Filter
open Meet.Weight (actual)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {l : Filter ℕ} {w D : ℕ → ℝ}

theorem width_room (hw : Meet.PositiveScale l w) (hc : Common l w D)
    {m : ℕ} (hm : 0 < m) (L : ℕ) :
    let ℓ := Real.log (width m)
    let T := Speed.time (Real.log (width L)) ℓ
    ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)), ∀ i ≤ k,
        4 * (width m : ℝ)^i ≤ Real.exp (x - ℓ*k) := by
  intro ℓ T
  have hb : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (Nat.one_le_cast.mpr (width_pos m))
  have h₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨h₁, h₂, _⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [round_time hw hc hm L (ℓ + Real.log 4), hw.large,
    (h₁.trans h₂).bound one_pos] with n hn hw' hk
  intro k x hx i hi
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs] at hk
  have hk' : (1 : ℝ) ≤ k := hw'.trans ((le_abs_self _).trans hk)
  have he := (div_le_iff₀ (Real.exp_pos _)).mp (hn x hx).2.1
  rw [← Real.exp_add, Real.exp_le_exp] at he
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hℓ
  have hg := mul_le_mul_of_nonneg_left hk' h₄
  calc
    _ = Real.exp (Real.log 4 + ℓ*i) := by
      change _ = Real.exp (Real.log 4 + Real.log (width m) * i)
      rw [Real.exp_add, mul_comm (Real.log (width m)), Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log hb]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [he, hh, hg, hk'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
