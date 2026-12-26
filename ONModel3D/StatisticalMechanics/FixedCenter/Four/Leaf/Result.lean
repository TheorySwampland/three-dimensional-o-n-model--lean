module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Saving

/-! The single-time radial equations for a subdivided finite graph and
the pointwise lower bound at large central coupling. See
centerstep/drift.md (5) and (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

variable {b : ℝ}

omit [Fintype E] [DecidableEq E] in
theorem central_strength (hs : 0 < s) (hs' : s ≤ b) (hi : 1/2 ≤ T i) :
    b⁻¹ ≤ 2 * (T i / s) := by
  rw [← one_div]
  refine (one_div_le_one_div_of_le hs hs').trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hi]) hs.le

theorem dissipation_ge (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hs' : s ≤ b) (hT : Pos T) (hi : T i ∈ Set.Icc (1/2:ℝ) 2)
    (hc : (512:ℝ)^4 ≤ T i / s) (hh : α i * T i ≤ (T i/s) ^ (1/4:ℝ)) :
    0 ≤ central u v α t s T i ∧ central u v α t s T i ≤ terminal u v α t s T i ∧
      terminal u v α t s T i * min (terminal u v α t s T i) b⁻¹ / 8192 -
        3 * Real.exp (-(1 / (2*Real.sqrt b))) ≤ dissipation u v α t s T i := by
  obtain ⟨hy, hxy, h⟩ := strong u v ha t hs hT hc hh
  exact ⟨hy, hxy, saving hc (hT i) hi.2 (hs.trans_le hs') (central_strength hs hs' hi.1)
    hy hxy h⟩

theorem dissipation_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (h : α i * T i ≤ T i / s) :
    0 ≤ dissipation u v α t s T i :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (central_nonneg u v ha t hs hT.nonneg i)
    (central_le u v ha t hs hT.nonneg h) _)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
