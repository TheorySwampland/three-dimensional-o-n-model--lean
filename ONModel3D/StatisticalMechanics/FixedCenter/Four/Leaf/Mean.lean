module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Variance

/-! The two edge means and their derivatives in the shared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

open Arrow (mean total cov load scale)
open Strand (pair)

/-- Logarithmic derivative of the mean of edge a with respect to radius i. -/
def response (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) (a : Bond E) :=
  cov (src u v) (dst V) (strength α s T) (bias t) (fun m => total m a)
    (load (pair (k i) (c i)))

theorem partial_mean (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) (a : Bond E) :
    HasPartial (fun R => mean (src u v) (dst V) (strength α s R) (bias t) a)
      (response u v α t s T i a / T i) T i := by
  have hf := Arrow.deriv_mean (src u v) (dst V) (strength_nonneg ha hs hT.nonneg)
    (bias t) (pair (k i) (c i)) 0 a
  rw [Arrow.scale_zero] at hf
  exact of_radial_scale hT hf (fun _ hr => by rw [strength_update α s hT i hr])

theorem partial_K (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => K u v α t s R i) (response u v α t s T i (k i) / T i) T i :=
  partial_mean u v ha t hs hT i (k i)

theorem partial_C (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => C u v α t s R i) (response u v α t s T i (c i) / T i) T i :=
  partial_mean u v ha t hs hT i (c i)

theorem response_diff (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    response u v α t s T i (c i) - response u v α t s T i (k i) =
      (T i / s)^2 - (α i * T i)^2 - C u v α t s T i ^ 2 + K u v α t s T i ^ 2 :=
  cancel_cov (link u v i) (off u v) (strength_nonneg ha hs hT.nonneg) (bias t)

theorem partial_drift (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => drift u v α t s R i)
      ((response u v α t s T i (k i) - (1/2 + K u v α t s T i)) / T i ^ 2) T i := by
  have hd := ((partial_const (1/2) T i).add (partial_K u v ha t hs hT i)).div
    (partial_coordinate T i) (hT i).ne'
  refine hd.value ?_
  rw [zero_add, div_mul_cancel₀ _ (hT i).ne', mul_one]

theorem partial_w (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => w u v α t s R i)
      ((response u v α t s T i (k i) - response u v α 0 s T i (k i) -
        terminal u v α t s T i) / T i ^ 2) T i := by
  have hd := ((partial_K u v ha t hs hT i).sub (partial_K u v ha 0 hs hT i)).div
    (partial_coordinate T i) (hT i).ne'
  refine hd.value ?_
  rw [← sub_div, div_mul_cancel₀ _ (hT i).ne', mul_one]
  rfl


theorem partial_z (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => z u v α t s R i)
      ((response u v α t s T i (c i) - response u v α 0 s T i (c i) -
        central u v α t s T i) / T i ^ 2) T i := by
  have hd := ((partial_C u v ha t hs hT i).sub (partial_C u v ha 0 hs hT i)).div
    (partial_coordinate T i) (hT i).ne'
  refine hd.value ?_
  rw [← sub_div, div_mul_cancel₀ _ (hT i).ne', mul_one]
  rfl


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
