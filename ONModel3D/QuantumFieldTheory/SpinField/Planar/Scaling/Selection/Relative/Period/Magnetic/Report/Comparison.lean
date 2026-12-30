module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test the full update on the affine segment, then remove its
small remainder. This bounds the scalar part at the center and
its Lipschitz constant throughout the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} {a r M K δ ε : ℝ}
open Speed.Depth.Chain.Lookup.Symmetry

variable {T : Trial L a} {A : ℝ → E} {B G : E → E}

structure Comparison (T : Trial L a) (A : ℝ → E) (B G : E → E) (r K δ : ℝ) : Prop where
  positive : 0 < r
  nonneg : 0 ≤ K
  model : ∀ x, G x = A (L x) + B x
  main : ∀ s t, |s-a| ≤ r → |t-a| ≤ r → Paired |s-t| K (A s) (A t)
  rest : ∀ x y, ‖x‖ ≤ T.radius r K → ‖y‖ ≤ T.radius r K → Paired ‖x-y‖ δ (B x) (B y)
  trial : Interval.Estimate a r (fun s => L (G (T.line s)))

namespace Comparison

variable (h : Comparison T A B G r K δ)
include h

theorem read (s : ℝ) : L (A s) = L (G (T.line s)) - L (B (T.line s)) := by
  rw [h.model,T.value,map_add,add_sub_cancel_right]

theorem error {x : E} (hx : ‖x‖ ≤ T.radius r K) : |L (B x)| ≤ ‖L‖ * δ := by
  rw [← Real.norm_eq_abs]
  exact L.le_opNorm_of_le (h.rest x x hx hx).left

theorem error_pair {x y : E} (hx : ‖x‖ ≤ T.radius r K) (hy : ‖y‖ ≤ T.radius r K) :
    |L (B x) - L (B y)| ≤ ‖L‖ * δ * ‖x-y‖ := by
  rw [← Real.norm_eq_abs,← map_sub,mul_right_comm]
  exact (L.le_opNorm_of_le (h.rest x y hx hy).diff).trans_eq (mul_assoc _ _ _).symm

variable (ht : T.Tolerance r K δ ε)
include ht

theorem center : |L (A a)-a| < r/4 := by
  have he := h.error (T.covers h.nonneg (show |a-a| ≤ r by simpa using h.positive.le))
  rw [h.read,sub_right_comm]
  exact (abs_sub _ _).trans_lt (by linarith only [h.trial.center,he,ht.center])

theorem slope {s t : ℝ} (hs : |s-a| ≤ r) (hh : |t-a| ≤ r) :
    |L (A s) - L (A t)| ≤ 1/4 * |s-t| := by
  have he := h.error_pair (T.covers h.nonneg hs) (T.covers h.nonneg hh)
  rw [T.distance,← mul_assoc,mul_right_comm _ |s-t|] at he
  have hl := he.trans (mul_le_mul_of_nonneg_right ht.slope (abs_nonneg _))
  rw [h.read,h.read,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [hl,h.trial.pair s t hs hh,abs_nonneg (s-t)]

theorem inside {x : E} (hx : x ∈ domain L a r (T.radius r K)) :
    domain L a r (T.radius r K) ∈ 𝓝 (G x) := by
  have hn : |a-a| ≤ r := by simpa using h.positive.le
  have hu := h.main (L x) a hx.2 hn
  have hv := h.rest x x hx.1 hx.1
  have hs := h.slope ht hx.2 hn
  have hm : |L (A (L x)) - a| ≤ r/2 :=
    (abs_sub_le _ (L (A a)) _).trans (by linarith only [hs,h.center ht,hx.2])
  rw [h.model]
  apply domain_mem
  · exact (norm_add_le _ _).trans_lt
      (lt_of_lt_of_le (by linarith only [hu.left,hv.left,ht.norm]) (T.large h.positive.le K))
  rw [map_add,add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (by linarith only [hm,h.error hx.1,ht.center,h.positive])

end Comparison
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
