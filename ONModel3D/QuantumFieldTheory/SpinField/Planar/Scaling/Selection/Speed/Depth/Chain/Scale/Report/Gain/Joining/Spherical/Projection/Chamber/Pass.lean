module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Entry

/-! Identify the signed transition with the given physical operator
by applying the same embedding to the centered input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

variable (p : W →L[ℝ] E) (q : E →L[ℝ] W) (s : J →L[ℝ] W)
    (a : W →L[ℝ] ℝ) (v : sheet ε) {R : ℝ}
    (hp : ‖p‖ ≤ R) (hv : 1+‖a‖*‖v‖ ≤ R) (hs : ∀ y, a (s y) = 0)
    (hR : 1 ≤ R) (hq : ∀ x, ‖q x‖ ≤ ‖x‖)
    (h : ε^2 = 1) (D : State E (N Graph) →L[ℝ] State E (N Graph))

theorem pass (x : State W (sheet ε)) :
    Carrier.pass (source p s a v hp hv hs) (target p q s (sheet ε) hR hq) (compress h D) x =
      frame q (axis h).pull (D (embed h (start p a v x))) := rfl

theorem pass_blind (hd : Carrier.Blind D) :
    Carrier.Blind (Carrier.pass (source p s a v hp hv hs)
      (target p q s (sheet ε) hR hq) (compress h D)) := by
  intro y
  have he : start p a v ((0,y),0) = ((0,y),0) := by
    change ((p 0,y-a 0 • v),0) = ((0,y),0)
    rw [map_zero,map_zero,zero_smul,sub_zero]
  change q (compress h D (start p a v ((0,y),0))).1.1 = 0
  rw [he,compress_blind h D hd,map_zero]

theorem scaled_blind {D : State E G →L[ℝ] State E G}
    (hd : Carrier.Blind D) (c : ℝ) : Carrier.Blind (c • D) := by
  intro y
  change c • (D ((0,y),0)).1.1 = 0
  rw [hd,smul_zero]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
