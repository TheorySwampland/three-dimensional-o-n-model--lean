module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Radial

/-! Differentiating the combined radial and angular density. The net
probability flux is written in terms of the two edge means at each leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

def timeRate (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  rate (α i) s (T i) - C u v α t s T i / s

def spaceRate (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  (1 + K u v α t s T i + C u v α t s T i) / T i - T i / s

def flux (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  (C u v α t s T i - K u v α t s T i) / (2*T i) - T i / (2*s)

theorem time_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) :
    HasDerivAt (fun y => density u v α t y T)
      (density u v α t s T * ∑ i, timeRate u v α t s T i) s := by
  refine (((time_radial α hs hT).add (time_logZ u v ha t hs hT)).exp).congr_deriv ?_
  simp only [density, Pi.add_apply, timeRate, sum_sub_distrib, ← sum_div, neg_div, ← sub_eq_add_neg]

theorem partial_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    HasPartial (density u v α t s)
      (density u v α t s T * spaceRate u v α t s T i) T i := by
  refine (((partial_radial α hs hT i).add (partial_logZ u v ha t hs hT i)).exp).value ?_
  unfold density spaceRate
  congr 1
  ring

theorem flux_eq (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ)
    (T : Side E → ℝ) (i : Side E) :
    flux u v α t s T i = 1/2 * spaceRate u v α t s T i - drift u v α t s T i := by
  unfold flux spaceRate drift
  ring

theorem flux_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    density u v α t s T * flux u v α t s T i =
      1/2 * partialD (density u v α t s) T i - density u v α t s T * drift u v α t s T i := by
  rw [flux_eq, (partial_density u v ha t hs hT i).eq]
  ring

theorem spaceRate_add (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ)
    (T : Side E → ℝ) (i : Side E) :
    spaceRate u v α t s T i =
      spaceRate u v α 0 s T i + w u v α t s T i + z u v α t s T i := by
  unfold spaceRate w z terminal central
  ring

theorem flux_add (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ)
    (T : Side E → ℝ) (i : Side E) :
    flux u v α t s T i =
      flux u v α 0 s T i + 1/2 * (z u v α t s T i - w u v α t s T i) := by
  unfold flux w z terminal central
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
