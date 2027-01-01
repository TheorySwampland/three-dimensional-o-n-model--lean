module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Direct

/-! The coupled relation holds after any final subarm. The argument
uses the actual label at the new scale and retains the same correction
for its magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Footprint (realize)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass Local)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Network.Eliminate (low)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u τ : ℝ} {t : Spacing} {n m b : ℕ}
    (h : Patch.Link M K τ t n b m) (x : Cell (n*b))

local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))
local notation "parent" => Cell.parent h.pos x
local notation "shift" => Band.shift K parent x
local notation "old" => Unroll.pitch h 0
local notation "new" => h.scale.pitch h.geometry


open Acceleration
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "V" => κ → ℝ
local notation "r" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem output_atom (hr : F.ratio.val = X.F.ratio.val) (hK : 24 ≤ K)
    {i j : ℕ} (he : i+j=m) (w : Local X.F u) (y : Flow.Family) (hw : Bonds w.val y)
    (hy : Unroll.Inside h x.center i (realize (Anchor.cell x) (Unroll.pitch h i) y)) :
    Paired M X.m.a δ η parent new (Shift.move shift (Unroll.direct X j (Calibration.High.atom X.m.a η w)))
      (ratio δ w.val y • M.raw σ
        (Unroll.current h (Anchor.cell x) i j (realize (Anchor.cell x) (Unroll.pitch h i) y))) := by
  let q := Band.shift K parent x
  let w' : Local X.F u :=
    ⟨Placement.translate q (Slot.arm X.F j w.val),Shift.inside X.h (short_shift h x hK) w j⟩
  let y' := Placement.translate q (Slot.arm X.F j y)
  have hf : Fits M parent new w' y' := by
    refine ⟨translated (arm hw X.F j) q,?_⟩
    change M.Valid Cell.center σ {parent}
      (realize (Anchor.cell parent) new (Placement.translate shift (Slot.arm X.F j y)))
    rw [output h x hr he]
    exact Unroll.tight_parent h (Unroll.tight h (Anchor.cell x) hy he)
  have hh := Paired.label (a := X.m.a) (δ := δ) (η := η) hf
  have hd : ratio δ w'.val y' = ratio δ w.val y :=
    (translate_ratio δ q _ _).trans (arm_ratio δ X.F j hw)
  have hg : realize (Anchor.cell parent) new y' =
      Unroll.current h (Anchor.cell x) i j (realize (Anchor.cell x) (Unroll.pitch h i) y) :=
    output h x hr he y
  rw [hd,hg] at hh
  rw [shifted X _ (short_shift h x hK)]
  exact hh

theorem direct_pair (hr : F.ratio.val = X.F.ratio.val) (hK : 24 ≤ K)
    {v : Mass X.F u} {Y : N Graph} (hv : Paired M X.m.a δ η x old v Y) :
    Paired M X.m.a δ η parent new (Shift.move shift (Unroll.direct X m v))
      (h.climb x Y) := by
  refine hv.transfer ((Shift.move shift).comp (Unroll.direct X m)) (h.climb x)
    (tested_shift X shift m) (tested_climb h x) ?_
  intro w y hy
  let g : M.Label Cell.center ε {x} := ⟨_,hy.2⟩
  rw [map_smul,Unroll.climb h x g]
  exact output_atom h x X hr hK (Nat.zero_add m) w y hy.1 (Unroll.initial_inside h hy.2)

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
