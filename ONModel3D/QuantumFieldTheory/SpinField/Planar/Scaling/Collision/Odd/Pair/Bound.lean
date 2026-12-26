module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-! Three-leg bounds after removing one pair. The two mixed terms
in the positivity estimate can retain different surviving legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian
open Collision.Ring (Stack factor factor_pos)

variable {ν : State} {z : UnitFn} {S : Stack} {Δ B T u ε : ℝ} {n d : ℕ}
  {P N : List Site} {p q v : Site}

theorem scale_mixed {a b x c r t : ℝ} (ht : 0 < t)
    (hb : |b| ≤ 256 * t) (ha : |a - x * b| ≤ c * r) :
    a / t ≤ 256 * |x| + c * (r / t) := by
  rw [div_le_iff₀ ht, add_mul, mul_assoc c, div_mul_cancel₀ _ ht.ne']
  have hx : x * b ≤ 256 * |x| * t := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm 256 |x|, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  linarith only [(abs_le.mp ha).2, hx]

/-- The surviving leg is on the second sheet, which has the same
folded average as the first. No sign is assumed for this leg. -/
theorem mixed_upper (hν : IsFreeBoundaryState betaChi ν) (hu : 0 < u)
    (hp : |Ring.link ν z n p v| ≤ 256 * factor Δ u)
    (h : |folded S ν z n Δ B P N [(false,q),(true,p)] [(true,v)] -
      folded S ν z n Δ B P N [(false,q)] [] * Cloud.site ν z n [p] [v]| ≤
        price d T * factor Δ ε) :
    mixed S ν z n Δ B P N u p q v ≤ 256 * |single S ν z n Δ B P N q| +
      price d T * (factor Δ ε / factor Δ u) := by
  have hs : folded S ν z n Δ B P N [(false,q)] [] = single S ν z n Δ B P N q :=
    folded_swap S ν z n Δ B P N [(true,q)] []
  rw [hs, Cloud.site_pair hν] at h
  rw [mixed, folded_perm S ν z n Δ B P N (List.Perm.swap (false,q) (true,p) [])
    (List.Perm.refl [(true,v)])]
  exact scale_mixed (factor_pos Δ hu) hp h

/-- The two mixed removals and the unmatched negative leg each
contribute one copy of the same normalized error. -/
theorem pair_of_mixed (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B) (hu : 0 < u)
    (hp : mixed S ν z n Δ B P N u p q v ≤ 256 * |single S ν z n Δ B P N q| +
      price d T * (factor Δ ε / factor Δ u))
    (hq : mixed S ν z n Δ B P N u q p v ≤ 256 * |single S ν z n Δ B P N p| +
      price d T * (factor Δ ε / factor Δ u))
    (hs : |folded S ν z n Δ B P N [(false,p),(false,q)] [(true,v)]| ≤ price d T * factor Δ ε) :
    |triple S ν z n Δ B P N u p q v| ≤
      256 * (|single S ν z n Δ B P N p| + |single S ν z n Δ B P N q|) +
      3 * price d T * (factor Δ ε / factor Δ u) := by
  have he : |surplus S ν z n Δ B P N u p q v| ≤ price d T * (factor Δ ε / factor Δ u) := by
    rw [surplus, abs_div, abs_of_pos (factor_pos Δ hu), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs (factor_pos Δ hu).le
  have hh := positive S hν z n Δ hB P N hu p q v
  rw [← add_sub_cancel_right (triple S ν z n Δ B P N u p q v) (surplus S ν z n Δ B P N u p q v)]
  refine (abs_sub _ _).trans ((add_le_add (hh.trans (add_le_add hp hq)) he).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
