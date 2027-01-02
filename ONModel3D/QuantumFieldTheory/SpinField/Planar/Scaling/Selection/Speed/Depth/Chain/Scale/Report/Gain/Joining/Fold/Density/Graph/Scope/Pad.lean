module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Fee
import Mathlib.Tactic.Linarith

/-! Add the physical insertion sphere next to a surviving item.
The original drawing can be far from the coordinate origin.
Only the two positions relative to the original label enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow Real
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} (F : Frame κ) {B W : ℝ} {T : ℝ} {x z : Point 2}
    {q : Sphere} {v : Flow.Family}

theorem pad (hB : 0 ≤ B) (hW : 1 ≤ W) (hT : 0 < T)
    (i : Fin v.1) (h₀ : exp (-(B*W)) ≤ T*(v.2 i).first)
    (h₁ : T*(v.2 i).first ≤ exp (B*W))
    (h₂ : radius (x + T • (v.2 i).center-z) ≤ exp (B*W))
    (hl : exp (-(B*W)) ≤ T*q.2.val) (hu : T*q.2.val ≤ exp (B*W))
    (hx : radius (x + T • q.1-z) ≤ exp (B*W)) :
    expense F.ratio.val (Flow.pad v q).2 ≤ expense F.ratio.val v.2 + overhead F B * W := by
  let d := 2*exp (B*W)/T
  let R := 2*exp (2*B*W)
  have hr : T*radius (q.1 - (v.2 i).center) ≤ 2*exp (B*W) := by
    have hd := Room.triangle (x+T • q.1) z (x+T • (v.2 i).center)
    rw [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul hT.le,
      radius_flip z] at hd
    linarith only [hd,hx,h₂]
  have hrd : q.2.val ≤ d := by
    apply (le_div_iff₀ hT).mpr
    linarith only [hu,exp_pos (B*W)]
  have hi : (v.2 i).first ≤ d := by
    apply (le_div_iff₀ hT).mpr
    linarith only [h₁,exp_pos (B*W)]
  have hg : d ≤ R*breadth F.ratio.val v.2 :=
    (factor_le hT h₀).trans (mul_le_mul_of_nonneg_left
      (((v.2 i).first_le F.ratio_ge).trans (last_le_breadth _ _ i))
      (mul_nonneg zero_le_two (exp_pos _).le))
  have hs := Room.grow_local (v := Room.seed q) (k := 1) F.ratio_ge i
    (fun _ => (le_div_iff₀ hT).mpr (by rw [mul_comm]; exact hr))
    hi q.2.property (fun _ => le_rfl) (fun _ => hrd) hrd hg le_rfl
    ((div_le_iff₀ q.2.property).mpr (factor_le hT hl)) (Room.count_seed q)
  exact hs.size.trans (add_le_add le_rfl (fee_le F hB hW))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
