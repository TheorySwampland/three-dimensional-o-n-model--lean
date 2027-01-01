module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Tested

/-! The local portion of the unforced response equals the station
scan of its spherical picture. This equality is tested against the
whole paired normal input, one row at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High
open Critical
open Filter
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {X : Supply κ Q Δ p d u η}
    {t : Grade.Sample l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Footprint (realize)
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Joint.Change (exterior)
open MarkStep.Top (Bonds)
open Finset

variable {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (h : Patch.Link M K τ s n b m)
    (x : Cell (n*b)) (r : Record X t v)

local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))
local notation "z₀" => Anchor.cell x
local notation "E" => Mass X.F u
local notation "B" => F.ratio.val
local notation "R" => exterior X.F X.h X.o v

variable (q : Patch.Station M Cell.center x H)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book t.L t.D F)

include r hq in
theorem input_row {i : ℕ} (hi : i ≤ m) {y : Mass X.F u} {Y : N Graph}
    (hc : Paired M X.m.a t.δ η x (Unroll.pitch h 0) y Y) :
    R (Unroll.direct X i y) = Unroll.sampled h x q t.δ i Y := by
  funext k
  have ht : Tested (fun y => R (Unroll.direct X i y) k) := by
    let π : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    obtain ⟨L,hL⟩ := Interpret.tested_exterior X.h X.o v π
    obtain ⟨L',hL'⟩ := tested_direct X i L
    exact ⟨L',fun y => (hL _).trans (hL' y)⟩
  refine hc.test ht (Unroll.sampled_test h x q t.δ hi k) ?_
  intro w y hy
  let g : M.Label Cell.center ε {x} := ⟨_,hy.2⟩
  have hp : Unroll.sampled h x q t.δ i (M.raw ε g.val) = Unroll.row h t z₀ 0 i g.val :=
    Unroll.scan h t x q hq g i hi
  rw [row h x r (show 0+i ≤ m by omega) w y hy.1 (Unroll.initial_inside h hy.2),map_smul]
  exact congrFun (congrArg (ratio t.δ w.val y • ·) hp.symm) k

include r hq in
theorem input (hτ : τ = X.m.a * X.F.ratio.val^3) {i : ℕ} (hi : i ≤ m)
    {y : Mass X.F u} {Y : N Graph}
    (hc : Paired M X.m.a t.δ η x (Unroll.pitch h 0) y Y) (Z : N Graph) :
    Unroll.source X v y (h.scan x q t.δ Z) i =
      Unroll.sampled h x q t.δ i (Y+Z) := by
  rw [Unroll.source,input_row h x r q hq hi hc,map_add (Unroll.sampled h x q t.δ i),
    add_comm _ (Unroll.sampled h x q t.δ i Y)]
  refine congrArg (Unroll.sampled h x q t.δ i Y + ·) ?_
  rw [Unroll.sampled_apply,← hτ]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
