module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Flux

/-! The two radial forward equations at fixed original and central
radii, as in the first two lines of centerstep/drift.md (5). The second
is written with the angular gain multiplying the ordinary density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [DecidableEq E] {T : Side E → ℝ} {f g : (Side E → ℝ) → ℝ}

theorem partialD_congr (hT : Pos T) (h : ∀ R, Pos R → f R = g R) (i : Side E) :
    partialD f T i = partialD g T i := by
  unfold partialD
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [lt_mem_nhds (hT i)] with r hr
  exact h _ (hT.update i hr)

theorem secondD_congr (hT : Pos T) (h : ∀ R, Pos R → f R = g R) (i : Side E) :
    secondD f T i = secondD g T i :=
  partialD_congr hT (fun _ hR => partialD_congr hR h i) i

variable [Fintype V] [Fintype E] [DecidableEq V] {α : Side E → ℝ} {s : ℝ}

theorem forward (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) :
    HasDerivAt (fun y => density u v α t y T)
      (1/2 * ∑ i, secondD (density u v α t s) T i -
        ∑ i, partialD (fun R => density u v α t s R * drift u v α t s R i) T i) s := by
  refine (time_density u v ha t hs hT).congr_deriv ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => leaf_equation u v ha t hs hT i

theorem ordinary (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T) :
    let m := density u v α 0
    let d := drift u v α 0
    HasDerivAt (fun y => m y T)
      (1/2 * ∑ i, secondD (m s) T i -
        ∑ i, partialD (fun R => m s R * d s R i) T i) s :=
  forward u v ha 0 hs hT

theorem tilted (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) :
    let m := fun y R => density u v α 0 y R * Real.exp (gain u v α t y R)
    let d := fun y R i => drift u v α 0 y R i + w u v α t y R i
    HasDerivAt (fun y => m y T)
      (1/2 * ∑ i, secondD (m s) T i -
        ∑ i, partialD (fun R => m s R * d s R i) T i) s := by
  intro m d
  have he (R : Side E → ℝ) (hR : Pos R) : density u v α t s R = m s R :=
    density_gain u v ha t hs hR.nonneg
  refine ((forward u v ha t hs hT).congr_deriv ?_).congr_of_eventuallyEq ?_
  · refine congrArg₂ (· - ·) (congrArg (1/2 * ·) (sum_congr rfl fun i _ =>
      secondD_congr hT he i)) (sum_congr rfl fun i _ => partialD_congr hT ?_ i)
    exact fun R hR => congrArg₂ (· * ·) (he R hR) (drift_add _ _ _ _ _ _ _)
  · filter_upwards [lt_mem_nhds hs] with y hy
    exact (density_gain u v ha t hy hT.nonneg).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
