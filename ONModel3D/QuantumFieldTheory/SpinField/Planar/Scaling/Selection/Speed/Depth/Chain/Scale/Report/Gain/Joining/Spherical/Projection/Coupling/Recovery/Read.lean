module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Recovery.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Link

/-! Both histories have zero entries outside the same finite time interval.
Testing the positive entries suffices to identify the entire line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Recovery

open Filter Finset
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low)
open Network.Flow.Slot (Mass Line)
open Network.Flow.Joint.Change (exterior exterior_analytic)
open Calibration.High
open Registration

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "V" => (κ → ℝ)
local notation "W" => Table.Map X.F.Tone
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

open BoundedContinuousFunction

theorem read_apply (m : ℕ) (v : W) (y : E) (k : ℤ) :
    read X m v y k = ∑ i : Fin (m+1), if k = (i.val:ℤ)+1 then
      exterior X.F X.h X.o v ((X.m.a • X.h.advance i.val) y) else 0 := by
  let A := exterior X.F X.h X.o v
  change Line.move 0 A (history X m (Line.atom y)) k = _
  rw [Line.move_apply,sub_zero,history,_root_.sum_apply]
  change A (evalCLM ℝ k _) = _
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change A (Line.move ((i.val:ℤ)+1) (X.m.a • X.h.advance i.val) (Line.atom y) k) = _
  rw [Line.move_apply,Line.atom_apply]
  simp only [sub_eq_zero]
  split
  · rfl
  rw [map_zero,map_zero]

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem entries (A : Fin (m+1) → Y →L[ℝ] V) (z : Y) (k : ℤ) :
    Arm.readings A z k = ∑ i : Fin (m+1), if k = (i.val:ℤ)+1 then
      Arm.readings A z ((i.val:ℤ)+1) else 0 := by
  simp only [Arm.readings_at]
  rw [Arm.readings,_root_.sum_apply]
  change evalCLM ℝ k _ = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => Arm.entry_apply i.val (A i) z k

end

open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Atlas (Cell)
open Registration.Arm (Anchor)
open Critical (Spacing)

variable {F : Frame κ} {M : Model F} {K H δ : ℝ} {s : Spacing}
    {n b m : ℕ} (h : Patch.Link M K (X.m.a*X.F.ratio.val^3) s n b m)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)

theorem equal (v : W) (y : E) (z : N Graph)
    (he : ∀ i : Fin (m+1), exterior X.F X.h X.o v ((X.m.a • X.h.advance i.val) y) =
      h.scan x q δ z ((i.val:ℤ)+1)) : read X m v y = h.scan x q δ z := by
  apply BoundedContinuousFunction.ext
  intro k
  rw [read_apply]
  simp only [he]
  let d := h.scale.rod h.geometry h.steps h.pos
  let Y := Patch.scan h.ready h.size (Anchor.cell x) q d
    (h.scale.guard h.steps h.pos) (h.scale.small h.steps h.pos) δ
  exact (entries (d.input (Anchor.cell x) h.price Y) z k).symm

end Coupling.Recovery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
