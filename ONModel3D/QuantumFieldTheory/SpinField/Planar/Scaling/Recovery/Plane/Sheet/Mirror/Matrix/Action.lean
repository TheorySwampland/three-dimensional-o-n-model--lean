module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Result

/-! The represented action of a fixed digit matrix on the actual whole plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction

open Filter Finset Matrix MeasureTheory
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}
variable (hν : IsFreeBoundaryState betaChi ν)

/-- The norm bound and finite-wave approximation specifying a whole-plane action. -/
def IsAction (M : Matrix (Row s) (Row s) ℂ) (T : Plane.Whole ν →L[ℂ] Plane.Whole ν) : Prop :=
  ‖T‖ ≤ ‖M‖ ∧ ∀ (l : Filter ℕ) (v : Plane.Whole ν),
    Tendsto (fun p => ‖Edge.Coarse.act s M p (Plane.restrict ν p v) - Plane.restrict ν p (T v)‖)
      (mesh l) (𝓝 0)

set_option maxHeartbeats 900000 in
include hν in
theorem exists_action (M : Matrix (Row s) (Row s) ℂ) : ∃ T : Plane.Whole ν →L[ℂ] Plane.Whole ν,
    IsAction M T :=
  Edge.Coarse.representation hν s M

def action (M : Matrix (Row s) (Row s) ℂ) : Plane.Whole ν →L[ℂ] Plane.Whole ν :=
  (exists_action hν M).choose

theorem action_spec (M : Matrix (Row s) (Row s) ℂ) : IsAction M (action hν M) :=
  Classical.choose_spec (exists_action hν M)

attribute [local irreducible] action

theorem action_bound (M : Matrix (Row s) (Row s) ℂ) : ‖action hν M‖ ≤ ‖M‖ :=
  (action_spec hν M).1

set_option maxHeartbeats 2000000 in
theorem action_limit (M : Matrix (Row s) (Row s) ℂ) (l : Filter ℕ) (v : Plane.Whole ν) :
    Tendsto (fun p : Index => ‖Edge.Coarse.act s M p (Plane.restrict ν p v) -
      Plane.restrict ν p (action hν M v)‖) (mesh l) (𝓝 0) := by
  have h : IsAction (ν := ν) M (action hν M) := action_spec hν M
  unfold IsAction at h
  obtain ⟨_, h⟩ := h
  exact h l v

set_option maxHeartbeats 900000 in
theorem action_unique (M : Matrix (Row s) (Row s) ℂ)
    (T : Plane.Whole ν →L[ℂ] Plane.Whole ν)
    (hT : ∀ (l : Filter ℕ) (v : Plane.Whole ν),
      Tendsto (fun p => ‖Edge.Coarse.act s M p (Plane.restrict ν p v) -
        Plane.restrict ν p (T v)‖) (mesh l) (𝓝 0)) :
    T = action hν M := by
  ext1 v
  have ht := (hT atTop v).add (action_limit hν M atTop v)
  rw [zero_add] at ht
  have h₀ : Tendsto (fun p => ‖Plane.restrict ν p (T v - action hν M v)‖) (mesh atTop) (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    rw [map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Edge.Coarse.act s M p (Plane.restrict ν p v)) _).trans_eq ?_
    rw [norm_sub_rev (Plane.restrict ν p (T v))]
  have he := tendsto_nhds_unique (Edge.Coarse.restrict_norm_limit hν atTop (T v - action hν M v)) h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction
end
