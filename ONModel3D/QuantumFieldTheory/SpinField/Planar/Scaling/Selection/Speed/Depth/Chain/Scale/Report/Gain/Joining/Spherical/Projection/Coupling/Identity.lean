module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Sum

/-! Recover the value against the same exterior at the parent
scale. Ordinary, re-emitted and mixed terms all use the measured
dual of the one sample. -/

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

variable {O : Graph} {L T : Table.Map Graph} (q : Patch.Station M Cell.center x H)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book t.L t.D F)
    (ho : Unroll.Outside h x.center O)
    (a : Unroll.Reads M t x O L T)
    (hτ : τ = X.m.a*X.F.ratio.val^3)
    (hd : ∀ u, (X.gram v)⁻¹ʳ u = t.D u)

include r hq ho a hτ hd in
theorem identity {y : Mass X.F u} {Y : N Graph}
    (hp : Paired M X.m.a t.δ η x (Unroll.pitch h 0) y Y)
    (Z : N Graph)
    (hy : M.forget Cell.center ε {x} (M.restrict Cell.center ε {x} (Y+Z)) = Y+Z) :
    N.eval _ (Y+Z) L = N.eval _
      (Stream.emit X (h.emit x t.δ) v m (y,h.scan x q t.δ Z) + h.climb x (Y+Z)) T := by
  rw [map_add (N.eval Graph) _ (h.climb x _),_root_.add_apply,
    add_comm _ (N.eval Graph (h.climb x (Y+Z)) T)]
  refine Unroll.sum_account (m := m) X v y (h.scan x q t.δ Z) _ _
    (Unroll.front h t z₀ O) (h.emit x t.δ) ((N.eval Graph).flip T).toLinearMap hd ?_ ?_ ?_
  · refine (Unroll.balance h t x q r.measured hq ho a hy).trans (congrArg (_ + ·)
      (sum_congr rfl fun j hj => ?_))
    rw [input h x r q hq hτ (mem_range.mp hj).le hp Z]
  · intro k hk i hi u
    rw [response h x r (i := i) (j := k-1-i) (by omega)]
    exact Unroll.front_step h t z₀ r.measured ho k hk i hi u
  intro i hi u
  rw [Unroll.template,_root_.smul_apply,← hτ,Unroll.write_normal h t x i _ (by omega)]
  exact Unroll.emitted_read h t x a (by omega) u

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
