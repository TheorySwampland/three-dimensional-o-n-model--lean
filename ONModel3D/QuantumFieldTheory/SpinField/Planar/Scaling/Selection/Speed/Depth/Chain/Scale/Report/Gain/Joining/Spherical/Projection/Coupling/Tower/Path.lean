module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path

/-! Assign one compatible chart to each visited width. The terminal
chart has zero scan, and the chart at a finer width uses the scan of the
next transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower.Measurement

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

variable (w : Measurement X sp M K s t v m b)

variable {r : ℕ} {c a τ : ℝ}
    (p₀ : Projection.Tower.Path b r c a τ)
    (last : Patch.Mesh M K (p₀.n (Fin.last r)))

include w last in
theorem mesh (i : Fin (r+1)) : Patch.Mesh M K (p₀.n i) := by
  refine Fin.reverseInduction last (fun j h => ?_) i
  rw [p₀.next]
  exact h.down w.configured.geometry w.steps w.positive

def castOutlet {q : ℕ} {a a₀ : ℝ} (e : n = q) (v : Patch.Outlet M K a a₀ s n) :
    Patch.Outlet M K a a₀ s q := e ▸ v

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem cast_twice {q : ℕ} {u₀ u₁ : ℝ} (e : n = q) (a : Patch.Outlet M K u₀ u₁ s n) :
    castOutlet e.symm
      (castOutlet e a) = a := by
  subst q
  rfl

def atLevel (i : Fin (r+1)) : Patch.Outlet M K τ₀ H s (p₀.n i) :=
  Fin.lastCases (motive := fun i => Patch.Outlet M K τ₀ H s (p₀.n i))
    (Patch.terminal M K τ₀ H s _ w.price.pos (abs_nonneg _))
    (fun j => castOutlet (p₀.next j).symm
      (w.outlet (w.mesh p₀ last j.succ))) i

theorem current (i : Fin r) :
    castOutlet (p₀.next i)
      (w.atLevel p₀ last i.castSucc) = w.outlet (w.mesh p₀ last i.succ) := by
  rw [atLevel,Fin.lastCases_castSucc]
  exact cast_twice (p₀.next i).symm _

theorem level_natural (i : Fin (r+1)) : Natural S (lookup X (w.atLevel p₀ last i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [atLevel,Fin.lastCases_last]
    exact terminal_natural X sp _ _
  rw [atLevel,Fin.lastCases_castSucc]
  have ht {q : ℕ} (e : p₀.n j.succ*b = q) :
      Natural S (lookup X (castOutlet e
        (w.outlet (w.mesh p₀ last j.succ)))) := by
    subst q
    exact w.natural (w.mesh p₀ last j.succ)
  exact ht (p₀.next j).symm

end Coupling.Tower.Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
