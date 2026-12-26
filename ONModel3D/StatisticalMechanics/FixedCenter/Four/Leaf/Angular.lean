module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Scale

/-! First derivatives of the logarithmic angular partition and of the
angular gain with respect to time and to the original leaf radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem time_logZ (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) :
    HasDerivAt (fun y => logZ u v α t y T) (-(∑ j, C u v α t s T j) / s) s := by
  have hf := Arrow.deriv_F (src u v) (dst V) (strength_nonneg ha hs hT.nonneg) (bias t) clock 0
  rw [Arrow.scale_zero, Fintype.sum_prod_type] at hf
  simp only [Fintype.sum_bool, clock, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add,
    mul_one] at hf
  exact of_time_scale hs hf (fun r hr => by rw [logZ, strength_time α T hs hr])

theorem partial_logZ (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (logZ u v α t s) ((K u v α t s T i + C u v α t s T i) / T i) T i := by
  let A := strength α s T
  let f := Arrow.mean (src u v) (dst V) A (bias t)
  have hf := Arrow.deriv_F (src u v) (dst V) (strength_nonneg ha hs hT.nonneg) (bias t)
    (Strand.pair (k i) (c i)) 0
  rw [Arrow.scale_zero] at hf
  have he (a : Bond E) : ∑ e, f e * (Pi.single a 1 : Bond E → ℝ) e = f a := by
    rw [sum_eq_single_of_mem a (mem_univ _), Pi.single_eq_same, mul_one]
    exact fun _ _ h => by rw [Pi.single_eq_of_ne h, mul_zero]
  have hg : ∑ e, f e * Strand.pair (k i) (c i) e = f (k i) + f (c i) := by
    simp only [Strand.pair, Pi.add_apply, mul_add, sum_add_distrib, he]
  exact of_radial_scale hT (hf.congr_deriv hg)
    (fun r hr => by rw [logZ, strength_update α s hT i hr])

theorem time_gain (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) :
    HasDerivAt (fun y => gain u v α t y T) (-(∑ j, central u v α t s T j) / s) s := by
  refine (((time_logZ u v ha t hs hT).sub (time_logZ u v ha 0 hs hT)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [central, sum_sub_distrib]; ring
  · filter_upwards [lt_mem_nhds hs] with r hr
    exact gain_eq u v ha t hr hT.nonneg

theorem partial_gain (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (gain u v α t s) (w u v α t s T i + z u v α t s T i) T i := by
  refine (((partial_logZ u v ha t hs hT i).sub (partial_logZ u v ha 0 hs hT i)).value
    ?_).congr hT (fun _ hy => gain_eq u v ha t hs hy.nonneg)
  unfold w z terminal central
  ring

theorem gradient (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    partialD (gain u v α t s) T i = w u v α t s T i + z u v α t s T i :=
  (partial_gain u v ha t hs hT i).eq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
