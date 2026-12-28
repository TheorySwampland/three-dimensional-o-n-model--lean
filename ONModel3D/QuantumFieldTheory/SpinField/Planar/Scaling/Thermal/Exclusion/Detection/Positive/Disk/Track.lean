module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Clock

/-! One observed trace per radius. The norm and a single scalar
overlap are equivalent to convergence to the corresponding vector
in the common frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State)
open Selection.Threshold (Fiber)
open Mixing (Resolution)
open Positive.Cross (Frame Measurements clock time)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {a : ℝ}
  {C : ℝ → Frame P l} {D : P.E →L[ℝ] P.E} {x : Resolution P}

def Tracks (C : ℝ → Frame P l) (N : ι → ℕ) (a : ℝ) (v : ι → ℕ → State)
    (x : Resolution P) (D : P.E →L[ℝ] P.E) : Prop :=
  ‖D‖ ≤ 1 ∧ ∀ k, Tendsto (fun i => dist (Cross.Plane.embed (v i (clock N a k i)))
    ((C (time a k)).lift i (D (x.state (k+3))))) l (𝓝 0)

theorem tracks_iff {b : Board l N a} {F : b.Action} {v : ι → ℕ → State}
    (hv : ∀ i p, Cross.vector b F i p = Cross.Plane.embed (v i p)) :
    Tracks C N a v x D ↔ Measurements C b F x D := by
  constructor
  · rintro ⟨hd,ht⟩
    refine ⟨hd,fun k => ?_,fun k => ?_⟩
    · apply ((C (time a k)).norm (D (x.state (k+3)))).congr_dist
      refine squeeze_zero (fun _ => dist_nonneg) ?_ (ht k)
      intro i
      rw [hv,dist_comm,Real.dist_eq,dist_eq_norm]
      exact abs_norm_sub_norm_le ..
    · have he := (C (time a k)).product (D (x.state (k+3))) (D (x.state (k+3)))
      rw [real_inner_self_eq_norm_sq] at he
      simpa only [hv] using Cross.inner_move he (ht k) ((C (time a k)).norm _)
  intro hm
  refine ⟨hm.contract,fun k => ?_⟩
  simpa only [hv] using (C (time a k)).strong _ (hm.norm k) (hm.weak k)

namespace Table

variable (b : Table l N a)

theorem forward_iff :
    Tracks C N a b.forward x D ↔ Measurements C b.board b.board.signed x D :=
  tracks_iff b.first

theorem backward_iff :
    Tracks C N a b.backward x D ↔
      Measurements C b.board (b.board.conjugate b.board.signed) x D :=
  tracks_iff b.second

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
