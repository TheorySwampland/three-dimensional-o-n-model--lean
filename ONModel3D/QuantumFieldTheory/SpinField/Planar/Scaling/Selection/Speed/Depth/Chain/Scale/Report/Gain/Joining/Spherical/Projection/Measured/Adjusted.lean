module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Match
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply both signed estimates after an arbitrary bounded
adjustment in the copy channel. The regular readout agrees
exactly with the ordinary course. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower
open Channel
open Coordinate

namespace Measured

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (hp : 0 ≤ p)

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {G V W : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : Projection.Section (Mass X.F u) V)
    (o : Projection.Section (Mass X.F u) W)
    {n m : ℕ} {c R K C : ℝ} {v : Table.Map X.F.Tone}

open Footprint
open Registration

variable {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {t : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X t}
    (j : SeedPair M s f μ₀)

local notation "Z" => Table.Map X.F.Tone

variable
    {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (a' : Projection.Section (Mass X.F u) V') {k e H D σ δ : ℝ}

namespace Admission

variable {X s hp a o j a'} {b : ℕ} {r : Cost k}
    (h : Admission X s hp a o j a' G r θ R K H b n v e)
    {z : Point 2} {Y : Carrier.State (Mass X.F u) G →L[ℝ] Carrier.State (Mass X.F u) G}

include h in
theorem even (hb : 0 < b) (hd : 3 ≤ d)
    (w : Law X G n v K z Y)
    (i : Carrier.Entry G (Carrier.ingress a o) (repEven X s hp a o) R)
    (l : Carrier.Entry G o.pull ((Carrier.ingress a o).comp (repEven X s hp a o)) R)
    (hy : Carrier.Blind (Carrier.pass i l Y))
    {A B' : W →L[ℝ] G} (ha : ‖A‖ ≤ H) (ho : ‖B'‖ ≤ H) :
    Carrier.Aligned (readEven X s hp a o) (repEven X s hp a o) (moveEven X a o n v z)
      (Carrier.change A B' (Carrier.pass i l Y)) z ((b:ℝ)^(-d)) r.c r.C := by
  obtain ⟨_,_,P,hP,hc,hf,he⟩ := h.ordinary
  have hh := he z Y w i l
  rw [← h.steps] at hh
  exact hf.aligned hb hd (zero_le_one.trans hP) ha ho (hh.relax (by positivity) hc le_rfl) hy

include h in
theorem odd (hb : 0 < b) (hθ : 0 ≤ θ)
    (w : Law X G n v K z Y)
    (i : Carrier.Entry G a'.push (First.graphInsert s hp X a') R)
    (l : Carrier.Entry G a'.pull (a'.push.comp (First.graphInsert s hp X a')) R)
    (hy : Carrier.Blind (Carrier.pass i l Y))
    {A B' : V' →L[ℝ] G} (ha : ‖A‖ ≤ H) (ho : ‖B'‖ ≤ H) :
    Carrier.Aligned (readOdd X s hp a') (repOdd X s hp a') (moveOdd X a' n v z)
      (Carrier.change A B' (factor X n v • Carrier.pass i l Y)) z
        ((b:ℝ)^(-(3+4*θ))) r.c r.C := by
  obtain ⟨_,_,P,hP,hc,hf,he⟩ := h.first
  have hh := he z Y w i l
  rw [← h.steps] at hh
  refine hf.aligned hb (by linarith) (zero_le_one.trans hP) ha ho
    (hh.relax (by positivity) hc le_rfl) ?_
  intro g
  change factor X n v • (Carrier.pass i l Y ((0,g),0)).1.1 = 0
  rw [hy,smul_zero]

end Admission

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
