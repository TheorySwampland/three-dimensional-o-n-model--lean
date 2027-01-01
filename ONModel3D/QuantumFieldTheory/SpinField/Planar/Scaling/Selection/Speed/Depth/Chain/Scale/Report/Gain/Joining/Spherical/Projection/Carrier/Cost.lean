module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for a step in the cell-dependent coordinates.
The direct arms and template returns are estimated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable (Q : E →L[ℝ] U) (S : U →L[ℝ] E) (q : V →L[ℝ] U)
    (a b : G →L[ℝ] V) (T : E × V →L[ℝ] E) (Y : E × V →L[ℝ] G)
    (R : G →L[ℝ] G)

variable {r B D : ℝ}

def gain (C B D : ℝ) := D * (C*(D+B)+C)

theorem move_bound (hr : ∀ x, Q (S x) = x)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hu : 0 ≤ r)
    (ha : ‖a‖ ≤ B) (hi : ‖leave S (q.comp a)‖ ≤ D) (ho : ‖enter S (q.comp b)‖ ≤ D)
    (ht : ∀ x z, Q x + q (a z) = 0 → ‖T (x,a z)‖ ≤ C*r*(‖x‖+‖a z‖))
    (hy : ∀ x z, Q x + q (a z) = 0 → ‖Y (x,a z)‖ ≤ C*r*(‖x‖+‖a z‖))
    (hR : ‖R‖ ≤ C*r)
    (x : State E G) (hx : coordinate Q x = 0) :
    ‖move S q a b T Y R x‖ ≤ gain C B D * r * ‖x‖ := by
  let w := leave S (q.comp a) x
  have he := high_input Q S q a hr x hx
  have hm : ‖w.1.1‖ + ‖a x.2‖ ≤ (D+B)*‖x‖ := by
    rw [add_mul]
    exact add_le_add ((first w).trans ((leave S (q.comp a)).le_of_opNorm_le hi x))
      (((a.le_of_opNorm_le ha x.2)).trans (mul_le_mul_of_nonneg_left (third x) hb))
  have hn : ‖step a T Y R w‖ ≤ C*r*((D+B)*‖x‖) + C*r*‖x‖ := by
    rw [step_apply]
    apply estimate
    · exact ((ht _ _ he).trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (norm_add_le ..).trans (add_le_add
        ((hy _ _ he).trans (mul_le_mul_of_nonneg_left hm (by positivity)))
        ((R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left (second x) (by positivity))))
    exact (((R.le_of_opNorm_le hR _).trans
      (mul_le_mul_of_nonneg_left (third x) (by positivity)))).trans (le_add_of_nonneg_left (by positivity))
  refine ((enter S (q.comp b)).le_of_opNorm_le ho (step a T Y R w)).trans
    ((mul_le_mul_of_nonneg_left hn hd).trans_eq ?_)
  unfold gain
  ring

theorem move_low (L : U →L[ℝ] U)
    (ht : ∀ x, ‖T (S x,0)‖ ≤ C*‖L x‖) (hy : ∀ x, ‖Y (S x,0)‖ ≤ C*‖L x‖)
    (x : U) : ‖move S q a b T Y R (pure (S x))‖ ≤ C*‖L x‖ := by
  rw [move_single]
  exact estimate _ (ht x) (hy x) (norm_zero.le.trans ((norm_nonneg _).trans (ht x)))

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
