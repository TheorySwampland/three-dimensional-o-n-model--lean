module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Rule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cell adjustment changes only the spherical copy of a low
representative. Its extra output is therefore controlled by the
kernel estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Tower
open QFTInfra.Foundation (Point)

variable {q : E →L[ℝ] U} {s : U →L[ℝ] E} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r c H : ℝ} {z : Point 2}
    {A B : E →L[ℝ] G}

def change (A B : E →L[ℝ] G) (D : State E G →L[ℝ] State E G) :=
  (adjust (-B)).comp (D.comp (adjust A))

theorem change_action (x : State E G) :
    adapted B (change A B D x) = D (adapted A x) :=
  (adapted B).apply_symm_apply _

def Blind (D : State E G →L[ℝ] State E G) : Prop :=
  ∀ y : G, (D ((0,y),0)).1.1 = 0

theorem Aligned.adjust_read (w : Aligned q s T D z r c K) (hd : Blind D) (x : U) :
    (change A B D (pure (s x))).1.1 = T (s x) := by
  change (D (adjust A (pure (s x)))).1.1 = _
  rw [adapt_pure,map_add,Prod.fst_add,Prod.fst_add,hd,w.read,add_zero]

theorem Aligned.adjust_cost (w : Aligned q s T D z r c K)
    (hk : 0 ≤ K) (hr : 0 ≤ r) (ha : ‖A‖ ≤ H)
    (hz : ‖z‖ ≤ c) (x : U) (hx : r*‖x‖ ≤ C*‖q (T (s x))‖) :
    ‖D (adjust A (pure (s x)))‖ ≤
      (2*K+K*H*‖s‖*C)*‖q (T (s x))‖ := by
  have hH := (norm_nonneg _).trans ha
  have h := w.high ((0,A (s x)),0) (map_zero q)
  rw [auxiliary] at h
  have h' := (A.le_of_opNorm_le ha (s x)).trans
    (mul_le_mul_of_nonneg_left (s.le_opNorm x) hH)
  have hm := (h.trans (mul_le_mul_of_nonneg_left h' (by positivity))).trans
    (le_of_eq (show K*r*(H*(‖s‖*‖x‖)) = K*H*‖s‖*(r*‖x‖) by ring))
  rw [adapt_pure,map_add,add_mul,mul_assoc (K*H*‖s‖) C]
  exact (norm_add_le _ _).trans (add_le_add (w.cost hz x)
    (hm.trans (mul_le_mul_of_nonneg_left hx (by positivity))))

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
