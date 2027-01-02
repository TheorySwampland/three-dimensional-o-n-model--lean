module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Program

/-! Each insertion has one exact new support. On that support equality
of physical columns implies equality on every lower-cost test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

open Global.Seed (Program columnAt)

theorem on_fixed {A : Finset Y} {x : N W}
    (hs : ∀ T : Table.Map W, (∀ w, w.1.seen = A → T w = 0) → N.eval _ x T = 0)
    (hp : ∀ T : Table.Map W, (∀ w, Located w → T w = 0) → N.eval _ x T = 0) :
    On A x := by
  intro T hT
  have he : Global.slice A x = x := by
    apply N.ext
    intro S
    rw [Global.slice,N.eval_push,← sub_eq_zero,← map_sub]
    refine hs _ fun w hw => ?_
    rw [← Table.eval_apply w,map_sub,Table.eval_apply,Table.eval_apply,N.pull_apply,
      id_eq,ite_eq_left hw,one_mul,sub_self]
  rw [← he,Global.slice,N.eval_push]
  refine hp _ fun w hw => ?_
  rw [N.pull_apply,id_eq]
  split
  next h => rw [hT w hw h,mul_zero]
  rw [zero_mul]

theorem On.scale {A : Finset Y} {x : N W} (hx : On A x) (c : ℝ) : On A (c • x) := by
  intro T ht
  rw [map_smul,_root_.smul_apply,hx T ht,smul_zero]

variable {A : ℝ} {L : Cell n → Global.Kernel (Cell n) Unit M n}
    (d : Program a θ B L r A)

def row (L : Y → Global.Kernel (Cell n) Unit M n) (p : Y) (u : Wide) (i : ℕ) (w : W) :=
  Surface.charge u w • L p u i w

include d in
theorem row_on (p : Y) (u : Wide) (i : ℕ) {w : W} (hw : Located w) :
    On (insert p w.1.seen) (row L p u i w) :=
  (on_fixed (d.visited p u i w) (d.placed p u i w hw)).scale _

variable (hl : a.val ≤ b.val) (hu : b.val ≤ θ.val)
include hl hu

theorem physical_row (p : Y) (i : ℕ) (w : W) :
    release d.size d.loss b r (row L p b i w) =
      reprice M (Reading.step_pos d.size) r (columnAt d.loss L p i w) := by
  rw [release,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,row,
    d.change p a b le_rfl hl hu i w]
  rfl

theorem release_row (p : Y) (i : ℕ) (w : W) :
    project M r (release d.size d.loss b r (row L p b i w)) =
      lift M (Reading.step_pos d.size) r (columnAt d.loss L p i w) :=
  congrArg (project M r) (physical_row d hl hu p i w)

include d in
theorem same_row (p : Y) (i : ℕ) {x y : W} (hx : Located x) (hy : Located y)
    (he : x.1.seen = y.1.seen) (hi : inventory x.2.val = inventory y.2.val) :
    view M n (row L p b i x) = view M n (row L p b i y) := by
  refine (row_on d p b i hx).same (r := r) ?_ d.size d.loss hl ?_
  · rw [he]
    exact row_on d p b i hy
  rw [release_row d hl hu,release_row d hl hu]
  exact d.permute p i x y hx hy he hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
