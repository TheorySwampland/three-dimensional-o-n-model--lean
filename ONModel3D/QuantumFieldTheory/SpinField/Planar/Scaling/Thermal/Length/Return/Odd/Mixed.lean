module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Pair.Bound

/-! Remove one mixed pair at the current temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision NonGaussian
open Collision.Ring (Stack)
open Collision.Odd (foldedAt folded_swap_at folded_perm_at price mixedAt singleAt scale_mixed
  tripleAt surplusAt)

variable {ν : State} {z : UnitFn} {S : Stack} {Γ : Ring.Gauge} {B T u ε : ℝ} {n d : ℕ}
  {P N : List Site} {p q v : Site}

theorem mixed_upper_at (hν : Active ν) (hu : 0 < u)
    (hp : |Ring.link ν z n p v| ≤ 256 * Γ.rate u)
    (h : |foldedAt S ν z n Γ B P N [(false,q),(true,p)] [(true,v)] -
      foldedAt S ν z n Γ B P N [(false,q)] [] * Cloud.site ν z n [p] [v]| ≤
        price d T * Γ.rate ε) :
    mixedAt S ν z n Γ B P N u p q v ≤ 256 * |singleAt S ν z n Γ B P N q| +
      price d T * (Γ.rate ε / Γ.rate u) := by
  have hs : foldedAt S ν z n Γ B P N [(false,q)] [] = singleAt S ν z n Γ B P N q :=
    folded_swap_at S ν z n Γ B P N [(true,q)] []
  rw [hs, site_pair hν] at h
  rw [mixedAt, folded_perm_at S ν z n Γ B P N (List.Perm.swap (false,q) (true,p) [])
    (List.Perm.refl [(true,v)])]
  exact scale_mixed (Γ.pos hu) hp h

/-- The two mixed removals and the unmatched negative leg each
contribute one copy of the same normalized error. -/
theorem pair_of_mixed_at (hν : Active ν) (hB : 0 < B) (hu : 0 < u)
    (hp : mixedAt S ν z n Γ B P N u p q v ≤ 256 * |singleAt S ν z n Γ B P N q| +
      price d T * (Γ.rate ε / Γ.rate u))
    (hq : mixedAt S ν z n Γ B P N u q p v ≤ 256 * |singleAt S ν z n Γ B P N p| +
      price d T * (Γ.rate ε / Γ.rate u))
    (hs : |foldedAt S ν z n Γ B P N [(false,p),(false,q)] [(true,v)]| ≤ price d T * Γ.rate ε) :
    |tripleAt S ν z n Γ B P N u p q v| ≤
      256 * (|singleAt S ν z n Γ B P N p| + |singleAt S ν z n Γ B P N q|) +
      3 * price d T * (Γ.rate ε / Γ.rate u) := by
  have he : |surplusAt S ν z n Γ B P N u p q v| ≤ price d T * (Γ.rate ε / Γ.rate u) := by
    rw [surplusAt, abs_div, abs_of_pos (Γ.pos hu), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs (Γ.pos hu).le
  have hh := positive_at S hν z n Γ hB P N hu p q v
  rw [← add_sub_cancel_right (tripleAt S ν z n Γ B P N u p q v) (surplusAt S ν z n Γ B P N u p q v)]
  refine (abs_sub _ _).trans ((add_le_add (hh.trans (add_le_add hp hq)) he).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
