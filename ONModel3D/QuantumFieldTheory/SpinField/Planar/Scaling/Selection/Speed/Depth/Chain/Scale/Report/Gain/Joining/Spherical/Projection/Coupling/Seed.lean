module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Result

/-! At the microscopic level the ordinary and spherical copies already
use the same narrowed word. Their unit correction equals one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Footprint (realize)
open Calibration.High
open Network.Flow.Slot (Mass Local)

variable {a : ℝ} {η : Wide} {i : Cell n} {x x' : Mass F' u} {z z' : N Graph}

local notation "σ" => (1/(n:ℝ))

open Footprint (SeedPair)
open Calibration.High (Supply)
open Network.Eliminate (low)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem seed (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (v : low Q Δ p) (hv : j.Correct g he l i δ v) :
    Paired M X.m.a δ η i (l.pitch g) (j.ordinary δ v) (j.picture g he l i δ v) := by
  intro L R hL
  refine hv.2.2 L R fun w hw => ?_
  let w' := Micro.small j.narrow.protect w j.scale.2 j.a j.narrow.small j.narrow.tuned hw
  have hc : count w'.val.2 = 0 := sum_eq_zero fun k _ => Micro.plain _ _ w.val k
  have hm := j.mount g he l
  have ht : Fits M i (l.pitch g) w' w'.val :=
    ⟨same _,j.narrow.valid w (Anchor.cell i) hm.cube hm.chart hm.lattice hm.room hw⟩
  have h := hL w' w'.val ht
  rw [Calibration.High.atom_unmarked _ _ _ hc,same_ratio,one_smul] at h
  exact h

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
