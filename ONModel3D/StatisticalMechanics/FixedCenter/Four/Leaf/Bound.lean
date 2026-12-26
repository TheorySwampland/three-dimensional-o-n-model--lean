module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Graph

/-! Edge statistics in the radial equations, including the degenerate
terminal bond when an original or central radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem terminal_eq (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    terminal u v α t s T i =
      Arrow.slope (src u v) (dst V) (strength α s T) (bias t) (k i) := by
  rw [terminal, K, K, bias_zero, Arrow.slope]

theorem central_eq (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    central u v α t s T i =
      Arrow.slope (src u v) (dst V) (strength α s T) (bias t) (c i) := by
  rw [central, C, C, bias_zero, Arrow.slope]

theorem K_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : 0 ≤ K u v α t s T i :=
  Arrow.mean_nonneg _ _ (strength_nonneg ha hs hT) _ _

theorem C_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : 0 ≤ C u v α t s T i :=
  Arrow.mean_nonneg _ _ (strength_nonneg ha hs hT) _ _

theorem K_zero_le (u v : E → V) (ha : 0 ≤ α)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : K u v α 0 s T i ≤ α i * T i := by
  rw [K, bias_zero, ← strength_k α s T i]
  exact Arrow.mean_zero_le _ _ (strength_nonneg ha hs hT) _

theorem C_zero_le (u v : E → V) (ha : 0 ≤ α)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : C u v α 0 s T i ≤ T i / s := by
  rw [C, bias_zero]
  exact Arrow.mean_zero_le _ _ (strength_nonneg ha hs hT) _

theorem C_zero_ge (u v : E → V) (ha : 0 ≤ α)
    (hs : 0 < s) (hT : Pos T) (i : Side E) : T i / s - 1 ≤ C u v α 0 s T i := by
  rw [C, bias_zero]
  exact Strand.mean_zero_ge _ _ (strength_nonneg ha hs hT.nonneg) (strength_c_pos α hs hT i)

theorem terminal_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : 0 ≤ terminal u v α t s T i := by
  rw [terminal_eq]
  exact Arrow.slope_nonneg _ _ (strength_nonneg ha hs hT) _ _

theorem central_nonneg (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) : 0 ≤ central u v α t s T i := by
  rw [central_eq]
  exact Arrow.slope_nonneg _ _ (strength_nonneg ha hs hT) _ _

theorem central_le (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (h : α i * T i ≤ T i / s) :
    central u v α t s T i ≤ terminal u v α t s T i := by
  rw [terminal_eq, central_eq]
  exact (link u v i).order (off _ _) (strength_nonneg ha hs hT) _ h

theorem terminal_le_K (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : 0 ≤ T) (i : Side E) :
    terminal u v α t s T i ≤ K u v α t s T i := sub_le_self _ (K_nonneg _ _ ha 0 hs hT i)

theorem drift_add (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :
    drift u v α t s T i = drift u v α 0 s T i + w u v α t s T i := by
  unfold drift w terminal
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
