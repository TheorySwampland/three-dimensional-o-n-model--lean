module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Direct

/-! Every transmitted atom in the triangular sum remains inside the
same smaller cap. The conclusion holds on the physical mixture with
the very same support as the unforced balance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Finset
open Letter.Period.Magnetic.Initial (Tested)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Sample l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (O : Graph)

local notation "z₀" => Anchor.cell x
local notation "V" => Mixed.Magnetic.globalAt p M

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

omit [Fintype κ] in
theorem focus_climb {y : N Graph}
    (hy : M.forget Cell.center ε {x} (M.restrict Cell.center ε {x} y) = y) :
    Focus M n x.center (h.climb x y) := by
  intro L hl
  refine on_support hy (Coupling.tested_climb h x L) Tested.zero fun g => ?_
  rw [climb h x g]
  exact hl _ (tight h z₀ (initial_inside h g.property) (Nat.zero_add m))

theorem focus_written {i j : ℕ} (he : i+1+j=m) (v : κ → ℝ) :
    Focus M n x.center (written h p z₀ i j v) := by
  unfold written
  refine Focus.sum _ fun k _ => Focus.smul _ (Focus.sum _ fun l _ => Focus.smul _ ?_)
  exact Focus.raw (tight h z₀ (template_inside h z₀ (show i < m by omega) l) he)

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {d p₀ u : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)] {θ : Wide}
    (X : Supply κ Q Δ p₀ d u θ) (v : Table.Map X.F.Tone)

theorem focus_emit (hτ : τ = X.m.a*X.F.ratio.val^3) (y : Slot.Mass X.F u)
    (w : Slot.Line (κ → ℝ)) :
    Focus M n x.center (Stream.emit X (h.emit x p.δ) v m (y,w)) := by
  rw [emit]
  refine Focus.sum _ fun i hi => ?_
  rw [mem_range] at hi
  have hs : i+1+(m-1-i)=m := by omega
  rw [template,_root_.smul_apply,← hτ,write_normal h p x i _ hs]
  exact focus_written h p x hs _

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
