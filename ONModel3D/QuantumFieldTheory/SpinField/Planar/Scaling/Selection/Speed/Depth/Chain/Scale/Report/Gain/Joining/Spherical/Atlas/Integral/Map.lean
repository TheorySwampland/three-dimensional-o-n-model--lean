module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Chart transfers and similarities multiply each leg by its local
length ratio. The volume correction is the cube of that ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set
open scoped Topology Classical

namespace Integral

variable {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}

structure Valid (D : Set (Point 2)) (T : Point 2 → Point 2) (w : Point 2 → ℝ) : Prop where
  injective : InjOn T D
  diff : ∀ x ∈ D, DifferentiableAt ℝ T x
  pos : ∀ x ∈ D, 0 < w x
  jac : ∀ x ∈ D, |(fderiv ℝ T x).det| = (w x)^3

theorem Valid.chain (h : Valid D T w) (g : Valid E S v) (he : MapsTo T D E) :
    Valid D (S ∘ T) (fun x => v (T x) * w x) := by
  refine ⟨g.injective.comp h.injective he,fun x hx =>
    (g.diff _ (he hx)).comp x (h.diff x hx),
    fun x hx => mul_pos (g.pos _ (he hx)) (h.pos x hx),?_⟩
  intro x hx
  rw [fderiv_comp x (g.diff _ (he hx)) (h.diff x hx),mul_pow,← g.jac _ (he hx),← h.jac _ hx,
    ← abs_mul]
  exact congrArg abs (LinearMap.det_comp _ _)

theorem change_valid {z p : Space} (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) :
    Valid (openDomain z p) (change z p) (fun x => unit x / unit (change z p x)) :=
  ⟨change_injOn hz hp,fun _ hx => change_diff hz hp hx,
    fun _ _ => div_pos (unit_pos _) (unit_pos _),fun _ hx => change_jacobian hz hp hx⟩

theorem affine (b : Point 2) {r : ℝ} (hr : 0 < r) (U : Set (Point 2)) :
    Valid U (fun x => r • x + b) (fun _ => r) := by
  have hd : Differentiable ℝ (fun x : Point 2 => r • x + b) := by fun_prop
  refine ⟨fun _ _ _ _ h => smul_right_injective _ hr.ne' (add_right_cancel h),
    fun x _ => hd x,fun _ _ => hr,?_⟩
  intro x _
  refine jacobian_of_distance (g := fun _ => r) (hd x) continuousAt_const hr ?_
  exact .of_forall fun y => by
    rw [add_sub_add_right_eq_sub,← smul_sub,Stress.Geometry.radius_smul hr.le]

theorem mirror (a : ℝ) (U : Set (Point 2)) :
    Valid U (Collision.Mirror.point a) (fun _ => 1) := by
  have hd : Differentiable ℝ (Collision.Mirror.point a) := by
    refine differentiable_pi.mpr fun i => ?_
    simp only [Collision.Mirror.point_apply]
    split <;> fun_prop
  have he (x y : Point 2) : QFTInfra.Foundation.radius
      (Collision.Mirror.point a y - Collision.Mirror.point a x) =
      1 * QFTInfra.Foundation.radius (y-x) := by
    rw [one_mul,← sq_eq_sq₀ (show 0 ≤ QFTInfra.Foundation.radius _ from Real.sqrt_nonneg _)
      (show 0 ≤ QFTInfra.Foundation.radius _ from Real.sqrt_nonneg _),radius_sq,radius_sq]
    simp [Collision.Mirror.point_apply]
    ring
  refine ⟨?_,fun x _ => hd x,fun _ _ => one_pos,fun x _ =>
    jacobian_of_distance (g := fun _ => 1) (hd x) continuousAt_const one_pos
      (.of_forall (he x))⟩
  intro x _ y _ h
  funext i
  have hi := congrFun h i
  rw [Collision.Mirror.point_apply,Collision.Mirror.point_apply] at hi
  split at hi <;> linarith

end Integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
