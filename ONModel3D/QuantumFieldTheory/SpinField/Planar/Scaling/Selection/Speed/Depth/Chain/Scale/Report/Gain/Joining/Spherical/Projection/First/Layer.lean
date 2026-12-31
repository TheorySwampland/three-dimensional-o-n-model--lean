module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After restricting to the first magnetic layer, the discarded
part within the original low band is controlled by its spectral
decay. The original high complement retains its own estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace First

variable {V E U Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

structure Layer (T : V →L[ℝ] V) (Q : V →L[ℝ] E) (S : E →L[ℝ] V)
    (L : E ≃L[ℝ] E) (K h : ℝ) where
  A : E →L[ℝ] V
  read : ∀ y, Q (S y) = y
  low : ∀ y, T (S y) = A (L y)
  cost : ‖A‖ ≤ K
  high : ∀ v, Q v = 0 → ‖T v‖ ≤ K*h*‖v‖

def overhead (Q : V →L[ℝ] E) (S : E →L[ℝ] V) := 1+‖S‖*‖Q‖+‖Q‖

variable {T : V →L[ℝ] V} {Q : V →L[ℝ] E} {S : E →L[ℝ] V}
    {L : E ≃L[ℝ] E} {K h : ℝ}

theorem remainder (Q : V →L[ℝ] E) (S : E →L[ℝ] V) (v : V) :
    ‖v-S (Q v)‖ ≤ (1+‖S‖*‖Q‖)*‖v‖ := by
  rw [add_mul,one_mul,mul_assoc]
  exact (norm_sub_le ..).trans (add_le_add le_rfl ((S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg S))))

theorem Layer.residual (w : Layer T Q S L K h) (p : Section E U)
    (hk : 0 ≤ K) {r : ℝ} (hr : 0 ≤ r) (hh : h ≤ r)
    (hl : ∀ x, p.pull x = 0 → ‖L x‖ ≤ r * ‖x‖)
    {v : V} (hv : p.pull (Q v) = 0) :
    ‖T v‖ ≤ K * overhead Q S * r * ‖v‖ := by
  have hz : Q (v - S (Q v)) = 0 := by rw [map_sub,w.read,sub_self]
  have he : ‖T (v-S (Q v))‖ ≤ K*r*((1+‖S‖*‖Q‖)*‖v‖) := by
    refine (w.high _ hz).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh hk) (remainder Q S v)
      (norm_nonneg _) (by positivity)

  have ha : ‖T (S (Q v))‖ ≤ K * (r * (‖Q‖ * ‖v‖)) := by
    rw [w.low]
    exact (w.A.le_of_opNorm_le w.cost _).trans (mul_le_mul_of_nonneg_left
      ((hl _ hv).trans (mul_le_mul_of_nonneg_left (Q.le_opNorm v) hr)) hk)
  rw [map_sub] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he ha).trans_eq (by unfold overhead; ring))

theorem Layer.normalized (w : Layer T Q S L K h) (p : Section E U)
    (hk : 0 ≤ K) {b Δ γ t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (hc : t*b^(3-Δ) ≤ 2)
    (hh : h ≤ b^(-γ))
    (hl : ∀ x, p.pull x = 0 → ‖L x‖ ≤ b^(-γ) * ‖x‖)
    {v : V} (hv : p.pull (Q v) = 0) :
    ‖(t • T) v‖ ≤ (2*K*overhead Q S) * b^(-(3+γ-Δ)) * ‖v‖ := by
  have hb' := zero_lt_one.trans_le hb
  have hu : 0 ≤ overhead Q S := by unfold overhead; positivity
  rw [_root_.smul_apply,norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (w.residual p hk (by positivity) hh hl hv) ht.le).trans ?_
  have he := mul_le_mul_of_nonneg_right (transverse_power (γ := γ) hb' hc)
    (show 0 ≤ K*overhead Q S*‖v‖ by positivity)
  linarith only [he]

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
