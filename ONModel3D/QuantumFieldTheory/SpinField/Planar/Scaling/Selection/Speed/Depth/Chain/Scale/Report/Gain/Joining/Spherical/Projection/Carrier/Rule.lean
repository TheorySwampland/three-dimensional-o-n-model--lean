module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At each edge the regular low reading agrees exactly. A bound
on the corresponding generator gives the price relative to the
actual reading on small shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open QFTInfra.Foundation (Point)

structure Aligned (q : E →L[ℝ] U) (s : U →L[ℝ] E) (T : E →L[ℝ] E)
    (D : State E G →L[ℝ] State E G) (z : Point 2) (r c K : ℝ) : Prop where
  high : ∀ x, coordinate q x = 0 → ‖D x‖ ≤ K*r*‖x‖
  read : ∀ y, (D (pure (s y))).1.1 = T (s y)
  cost : ‖z‖ ≤ c → ∀ y, ‖D (pure (s y))‖ ≤ 2*K*‖q (T (s y))‖

variable {q : E →L[ℝ] U} {s : U →L[ℝ] E} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r c : ℝ} {z : Point 2}

theorem aligned {L : U ≃L[ℝ] U}
    (w : First.Layer D (coordinate q) (insert s) L K r)
    (hk : 0 ≤ K) (he : ∀ y, (D (pure (s y))).1.1 = T (s y))
    (hc : ‖z‖ ≤ c → ‖1 - (coordinate q).comp w.A‖ ≤ 1/2) :
    Aligned q s T D z r c K := by
  refine ⟨w.high,he,?_⟩
  intro hz y
  have ha := (1-(coordinate q).comp w.A).le_of_opNorm_le (hc hz) (L y)
  change ‖L y - coordinate q (w.A (L y))‖ ≤ 1/2*‖L y‖ at ha
  have hb : ‖L y‖ ≤ 2*‖coordinate q (w.A (L y))‖ := by
    linarith only [norm_le_norm_sub_add (L y) (coordinate q (w.A (L y))),ha]
  rw [← w.low] at hb
  change ‖L y‖ ≤ 2*‖q (D (pure (s y))).1.1‖ at hb
  rw [he] at hb
  change ‖D (insert s y)‖ ≤ _
  rw [w.low]
  exact (w.A.le_of_opNorm_le w.cost (L y)).trans
    ((mul_le_mul_of_nonneg_left hb hk).trans_eq (by ring))

theorem Aligned.relax (w : Aligned q s T D z r c K) (hr : 0 ≤ r)
    {c' K' : ℝ} (hc : c' ≤ c) (hk : K ≤ K') :
    Aligned q s T D z r c' K' where
  high x h := (w.high x h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hr) (norm_nonneg _))
  read := w.read
  cost h y := (w.cost (h.trans hc) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk two_pos.le) (norm_nonneg _))

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
