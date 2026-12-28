module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Marginal

/-! The physical endpoint collars of Fl12 fit inside the protected
sets even after including one more layer of nearest neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Thermal.Ring (Fits radius inner)

variable {B K n : ℕ} {x : Site}

/-- Include the rounding error of each endpoint and allow the entire
exterior of the outer collar. -/
def collarSites (B K n : ℕ) : Set Site :=
  {x | ‖x‖ ≤ B * inner B K * n + 1 ∨ (n : ℝ) / B ≤ ‖x‖ + 1}

theorem protected_inner (hB : 8 < B) (hn : Fits B K n)
    (hx : ‖x‖ ≤ B * inner B K * n + 1) : ‖x‖ ≤ (radius B K n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hn.outer_steps)
  have hr : (10 : ℝ) ≤ radius B K n := by exact_mod_cast radius_lower hB hn
  linarith only [hx, hr, (lt_div_iff₀ hn').mp hn.near]

theorem protected_outer (hB : 8 < B) (hK : 256 ≤ K) (hn : Fits B K n)
    (hx : (n : ℝ) / B ≤ ‖x‖ + 1) : 2 * (K : ℝ) * radius B K n ≤ ‖x‖ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hn.outer_steps)
  have hb : (0 : ℝ) < B := by positivity
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast hK
  have hr : (10 : ℝ) ≤ radius B K n := by exact_mod_cast radius_lower hB hn
  have hh : 4 * (((K : ℝ) - 1) * radius B K n) < (n : ℝ) / B := by
    have h := (div_lt_div_iff₀ hn' (show 0 < (4 : ℝ) * B by positivity)).mp hn.far
    rw [lt_div_iff₀ hb]
    linarith only [h]
  nlinarith only [hh, hx, hr, hk]

theorem subset (hB : 8 < B) (hK : 256 ≤ K) (hn : Fits B K n) :
    collarSites B K n ⊆ ends K (radius B K n) :=
  fun _ hx => Or.imp (protected_inner hB hn) (protected_outer hB hK hn) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
