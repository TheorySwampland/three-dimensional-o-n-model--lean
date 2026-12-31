module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Row
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Sum the local rows before pairing with any exterior graph. The same test characterizes the support of the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}
variable {C D : ℝ}


namespace Row

variable {ι : Type} {c : ι → ℝ} (P : ∀ i, Row F u r X (c i)) (h : HasSum c C)

include h in
theorem summable (w : Fiber F u r X) : Summable fun i => (P i).run w :=
  Summable.of_norm_bounded (h.summable.mul_left (budget F X w.val))
    (fun i => (P i).bound w)

include h in
theorem eval_sum (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (∑' i, (P i).run w) f = ∑' i, N.eval _ ((P i).run w) f :=
  ((ContinuousLinearMap.apply ℝ ℝ f).comp (N.eval _)).map_tsum (summable P h w)

def sum [Countable ι] : Row F u r X C where
  run w := ∑' i, (P i).run w
  test f := by
    simp only [eval_sum P h]
    exact Measurable.tsum fun i => (P i).test f
  nonneg := h.tsum_eq ▸ tsum_nonneg (fun i => (P i).nonneg)
  bound w := tsum_of_norm_bounded (h.mul_left (budget F X w.val)) (fun i => (P i).bound w)
  located w _ hy hw f hf := by
    rw [eval_sum P h]
    simp only [fun i => (P i).located w hy hw f hf,tsum_zero]

end Row

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
