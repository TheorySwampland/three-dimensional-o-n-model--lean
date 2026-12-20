module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-! Regularity of the constrained envelope in continuity/sphere.md, (1).
Convexity in the field and concavity in its square give opposite
inequalities for the two one-sided derivatives on the positive axis. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set Filter Topology

variable {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Ioi 0) φ)
  (hs : ConcaveOn ℝ (Ioi 0) (fun t => φ (Real.sqrt t)))

include hc hs

theorem differentiableAt_envelope {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ φ x := by
  have hi : x ∈ interior (Ioi (0 : ℝ)) := by rwa [isOpen_Ioi.interior_eq]
  have hl := hc.hasDerivWithinAt_leftDeriv_of_mem_interior hi
  have hr := hc.hasDerivWithinAt_rightDeriv_of_mem_interior hi
  have hx2 := sq_pos_of_pos hx
  have hy : x ^ 2 ∈ interior (Ioi (0 : ℝ)) := by rwa [isOpen_Ioi.interior_eq]
  have he : x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
  have hsl : MapsTo Real.sqrt (Iio (x ^ 2)) (Iio x) :=
    fun _ ht => ((Real.sqrt_lt_sqrt_iff_of_pos hx2).mpr ht).trans_eq he.symm
  have hsr : MapsTo Real.sqrt (Ioi (x ^ 2)) (Ioi x) :=
    fun _ ht => he.trans_lt (Real.sqrt_lt_sqrt hx2.le ht)
  have hd := Real.hasDerivAt_sqrt hx2.ne'
  have dl := (hl.comp_of_eq (x ^ 2) hd.hasDerivWithinAt hsl he).neg
  have dr := (hr.comp_of_eq (x ^ 2) hd.hasDerivWithinAt hsr he).neg
  have hrev := hs.neg.leftDeriv_le_rightDeriv_of_mem_interior hy
  change derivWithin (-(φ ∘ Real.sqrt)) (Iio (x ^ 2)) (x ^ 2) ≤
    derivWithin (-(φ ∘ Real.sqrt)) (Ioi (x ^ 2)) (x ^ 2) at hrev
  rw [dl.derivWithin (uniqueDiffWithinAt_Iio _), dr.derivWithin (uniqueDiffWithinAt_Ioi _),
    neg_le_neg_iff] at hrev
  have hp : 0 < 1 / (2 * Real.sqrt (x ^ 2)) :=
    one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hx2))
  have heq := (hc.leftDeriv_le_rightDeriv_of_mem_interior hi).antisymm
    ((mul_le_mul_iff_left₀ hp).mp hrev)
  rw [heq] at hl
  exact (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hl,
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hr⟩).differentiableAt

theorem continuousOn_deriv_envelope : ContinuousOn (deriv φ) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ φ x :=
    fun _ hx => differentiableAt_envelope hc hs hx
  have : OrdConnected (deriv φ '' Ioi 0) := hc.1.ordConnected.image_deriv hd
  have hm : Monotone (imageFactorization (deriv φ) (Ioi 0)) :=
    fun _ _ h => hc.monotoneOn_deriv hd (Subtype.property _) (Subtype.property _) h
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtypeVal.comp (hm.continuous_of_surjective imageFactorization_surjective))

theorem deriv_envelope_eq {x : ℝ} (hx : 0 < x) {a b : ℝ}
    (hl : ∀ t : ℝ, 0 < t → t * a + b ≤ φ t) (he : x * a + b = φ x) :
    deriv φ x = a := by
  have hm : IsLocalMin (fun t => φ t - (t * a + b)) x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    change φ x - (x * a + b) ≤ φ t - (t * a + b)
    rw [he, sub_self]
    exact sub_nonneg.mpr (hl t ht)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((differentiableAt_envelope hc hs hx).hasDerivAt.sub
      ((hasDerivAt_mul_const a).add_const b)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
