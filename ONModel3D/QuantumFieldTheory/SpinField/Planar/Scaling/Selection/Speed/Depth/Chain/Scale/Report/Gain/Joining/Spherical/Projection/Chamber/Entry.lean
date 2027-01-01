module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Restriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual centered input in the even sector subtracts the same
scalar from the regular coordinate and the spherical vacuum picture. -/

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

open Projection.Carrier (regular picture mixed)

variable (p : W →L[ℝ] E) (q : E →L[ℝ] W) (s : J →L[ℝ] W)
    (a : W →L[ℝ] ℝ) (v : G) {R : ℝ}

def start : State W G →L[ℝ] State E G :=
  ((p.comp regular).prod (picture - (a.comp regular).smulRight v)).prod mixed

theorem start_apply (x : State W G) :
    start p a v x = ((p x.1.1,x.1.2-a x.1.1 • v),x.2) := rfl

theorem start_bound (hp : ‖p‖ ≤ R) (hv : 1+‖a‖*‖v‖ ≤ R) :
    ‖start p a v‖ ≤ R := by
  have h₁ := le_trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg a) (norm_nonneg v))) hv
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h₁) fun x => ?_
  rw [start_apply]
  refine Carrier.estimate _ ?_ ?_ ((Carrier.third x).trans
    (le_mul_of_one_le_left (norm_nonneg x) h₁))
  · exact (p.le_of_opNorm_le hp _).trans
      (mul_le_mul_of_nonneg_left (Carrier.first x) (zero_le_one.trans h₁))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  calc
    _ ≤ ‖x‖ + (‖a‖ * ‖x‖) * ‖v‖ :=
      add_le_add (Carrier.second x) (mul_le_mul_of_nonneg_right
        (a.le_opNorm_of_le (Carrier.first x)) (norm_nonneg _))
    _ = (1+‖a‖*‖v‖)*‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (norm_nonneg x)

def source (hp : ‖p‖ ≤ R) (hv : 1+‖a‖*‖v‖ ≤ R) (hs : ∀ y, a (s y) = 0) :
    Carrier.Entry G p s R where
  run := start p a v
  bound := start_bound p a v hp hv
  reg _ := rfl
  rep y := by
    change ((p (s y),(0:G)-a (s y) • v),0) = ((p (s y),0),0)
    rw [hs,zero_smul,sub_zero]

def target (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hR : 1 ≤ R) (hq : ∀ x, ‖q x‖ ≤ ‖x‖) :
    Carrier.Entry G q (p.comp s) R where
  run := frame q 1
  bound := ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hR) fun x =>
    (frame_cost (b := (1:G →L[ℝ] G)) hq (fun _ => le_rfl) x).trans
      (le_mul_of_one_le_left (norm_nonneg x) hR)
  reg _ := rfl
  rep _ := frame_pure _ _ _

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
