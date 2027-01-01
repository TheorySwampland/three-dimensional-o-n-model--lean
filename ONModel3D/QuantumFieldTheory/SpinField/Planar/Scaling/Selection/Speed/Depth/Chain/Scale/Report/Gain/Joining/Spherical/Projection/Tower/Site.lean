module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Read one graph coordinate in each cell of a full activity
space. Extracting and reinserting the one-cell part commutes with
every spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {V E W X Z : Type*} [Fintype X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K C : ℝ}

structure Site (V W X Z : Type*) [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K : ℝ) where
  put : (X → W) →L[ℝ] V
  get : V →L[ℝ] (X → W)
  price : ‖put‖ ≤ K
  cost : ‖get‖ ≤ K
  retract : ∀ x, get (put x) = x
  r : Z → X → ℝ
  P : Z → V ≃L[ℝ] V
  read : ∀ z x, get (P z x) = weight (r z) (get x)
  write : ∀ z x, P z (put x) = put (weight (r z) x)

namespace Site

variable (s : Site V W X Z K) (q : W →L[ℝ] E) (b : E →L[ℝ] W)

def Q : V →L[ℝ] X → E := (bundle fun _ => q).comp s.get

def S : (X → E) →L[ℝ] V := s.put.comp (bundle fun _ => b)

theorem project (h : ∀ y, q (b y) = y) (x) : s.Q q (s.S b x) = x := by
  rw [Q,S,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.retract]
  exact funext fun i => h (x i)

theorem evaluate (z : Z) (x : V) : weight (s.r z) (s.Q q x) = s.Q q (s.P z x) := by
  rw [Q,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.read,bundle_weight]

theorem represent (z : Z) (x : X → E) : s.P z (s.S b x) = s.S b (weight (s.r z) x) := by
  rw [S,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.write,bundle_weight]

theorem norm_Q (hk : 0 ≤ K) (h : ‖q‖ ≤ K) : ‖s.Q q‖ ≤ K^2 := by
  rw [sq]
  exact ((bundle (fun _ : X => q)).opNorm_comp_le s.get).trans
    (mul_le_mul (bundle_bound hk (fun _ => h)) s.cost (norm_nonneg s.get) hk)

theorem norm_S (hk : 0 ≤ K) (h : ‖b‖ ≤ K) : ‖s.S b‖ ≤ K^2 := by
  rw [sq]
  exact (s.put.opNorm_comp_le (bundle fun _ => b)).trans
    (mul_le_mul s.price (bundle_bound hk (fun _ => h)) (norm_nonneg _) hk)

theorem inlet_bound (h : ‖1-q.comp b‖ ≤ 1/2) :
    ‖1-(s.Q q).comp (s.S b)‖ ≤ 1/2 := by
  have he : 1-(s.Q q).comp (s.S b) = bundle (fun _ : X => 1-q.comp b) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [_root_.sub_apply,ContinuousLinearMap.comp_apply,Q,S,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.retract]
    rfl
  rw [he]
  exact bundle_bound (by norm_num) (fun _ => h)

end Site

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
