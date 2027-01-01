module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Result

/-! The observed top row of a narrowed word and the ordinary
reading at the same level differ by exactly the retuning factor.
The conclusion uses the real printed functional of the sample. -/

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

include r in
theorem top {i : ℕ} (hi : i ≤ m+1) (w : Local X.F u) (y : Flow.Family)
    (hw : Bonds w.val y)
    (hy : M.Valid (fun _ : Unit => x.center) (Unroll.level F n b i) {()}
      (realize z₀ (Unroll.pitch h i) y)) (k : κ) :
    (R (Calibration.High.atom X.m.a η w)) k =
      ratio t.δ w.val y * ∑ j, (F.ends.left k j * Patch.correction F s t.δ j) *
        (Patch.union (realize z₀ (Unroll.pitch h i) y)
          (Patch.image z₀ (Unroll.pitch h i) s (F.ends.outer j))).value (Anchor.cell x).pole book t.L t.D F := by
  have hk : (Unroll.pitch h i).val / K = Unroll.level F n b i :=
    mul_div_cancel_left₀ _ h.geometry.pos.ne'
  have hu : Patch.UnitAt F K ((Unroll.pitch h i).val / K) (Unroll.pitch h i) :=
    hk.symm ▸ Unroll.unitAt h hi
  have hh := MarkStep.Top.read t r.measured X.h.fit r.protect r.ratio r.ends h.ready h.size
    hu z₀ (w := w) hw (by rwa [hk]) k
  rw [r.gather,ratio,div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _
    (positive _ _).ne']

include r in
theorem row {i j : ℕ} (hi : i+j ≤ m) (w : Local X.F u) (y : Flow.Family)
    (hw : Bonds w.val y)
    (hy : Unroll.Inside h x.center i (realize z₀ (Unroll.pitch h i) y)) :
    R (Unroll.direct X j (Calibration.High.atom X.m.a η w)) =
      ratio t.δ w.val y • Unroll.row h t z₀ i j (realize z₀ (Unroll.pitch h i) y) := by
  let w' := Slot.armLabel X.h.fit X.h.upper X.h.lower j w
  let y' := Slot.arm X.F j y
  have hb : Bonds w'.val y' := arm hw X.F j
  have hg : M.Valid (fun _ : Unit => x.center) (Unroll.level F n b (i+j+1)) {()}
      (realize z₀ (Unroll.pitch h (i+j+1)) y') := by
    unfold y'
    rw [step h r.ratio]
    exact Unroll.current_valid h z₀ hy hi
  rw [Unroll.direct_atom]
  funext k
  have ht := top h x r (i := i+j+1) (Nat.succ_le_succ hi) w' y' hb hg k
  have hv : ratio t.δ w'.val y' = ratio t.δ w.val y := arm_ratio t.δ X.F j hw
  rw [hv,show realize z₀ (Unroll.pitch h (i+j+1)) y' = _ from
    step h r.ratio z₀ i j y] at ht
  rw [Pi.smul_apply,smul_eq_mul]
  exact ht

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
