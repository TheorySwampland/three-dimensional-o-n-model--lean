module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Phase
import Mathlib.Tactic.Linarith

/-! Isometric signed sheets on the normal graph space. Both
picture and mixed coordinates have to lie in the same signed subspace. -/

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

def shadow (r : G →L[ℝ] G) (ε : ℝ) : G →L[ℝ] G := (2:ℝ)⁻¹ • (1 + ε • r)

theorem shadow_apply (r : G →L[ℝ] G) (ε : ℝ) (x : G) :
    shadow r ε x = (2:ℝ)⁻¹ • (x + ε • r x) := rfl

theorem short (r : G →L[ℝ] G) (hr : ∀ y, ‖r y‖ = ‖y‖)
    (h : ε^2 = 1) (x : G) : ‖shadow r ε x‖ ≤ ‖x‖ := by
  have he : |ε| = 1 := (sq_eq_sq₀ (abs_nonneg ε) zero_le_one).mp
    (by rw [sq_abs,h,one_pow])
  rw [shadow_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,he,hr,one_mul]
  linarith

structure Signed (a : Projection.Section G W) (r : G →L[ℝ] G) (ε : ℝ) : Prop where
  norm : ∀ y, ‖a.push y‖ = ‖y‖
  fixed : ∀ y, r (a.push y) = ε • a.push y
  average : ∀ x, a.push (a.pull x) = shadow r ε x

theorem Signed.contract {a : Projection.Section G W} {r : G →L[ℝ] G}
    (s : Signed a r ε) (hr : ∀ y, ‖r y‖ = ‖y‖)
    (h : ε^2 = 1) (x : G) : ‖a.pull x‖ ≤ ‖x‖ := by
  rw [← s.norm,s.average]
  exact short r hr h x

theorem Signed.project {a : Projection.Section G W} {r : G →L[ℝ] G}
    (s : Signed a r ε) (h : ε^2 = 1) {x : G} (hx : r x = ε • x) : a.push (a.pull x) = x := by
  rw [s.average,shadow_apply,hx,smul_smul,← sq,h,one_smul,
    ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
