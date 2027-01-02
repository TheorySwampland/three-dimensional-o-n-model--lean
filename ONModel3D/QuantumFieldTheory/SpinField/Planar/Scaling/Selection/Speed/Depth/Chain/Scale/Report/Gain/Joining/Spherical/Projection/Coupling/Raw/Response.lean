module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Physical

/-! Identify the response to a whole current column including its pitch correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw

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
    {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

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
theorem response {i j : ℕ} (hij : i+1+j ≤ m) (y : κ → ℝ) :
    Unroll.rear X v j y = Unroll.Raw.response h t z₀ i j y := by
  change R (Unroll.direct X j (X.c.column η y)) = _
  rw [column X.c r.ends X.m.a η y,Unroll.Raw.response]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun k _ => congrArg (y k • ·) (sum_congr rfl fun l _ => ?_)
  have hr := row h x r hij (label X.c r.ends l) ((F.ends.inner l).at s Frame.unit)
    (pattern_bond _ (tiny_le h.ready)) (template_word h x (by omega) l)
  change _ = (F.ends.right k l * Patch.factor F s t.δ l) • _
  rw [hr,mul_smul,← template_ratio,pattern_image]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw
end
