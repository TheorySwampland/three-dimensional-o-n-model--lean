module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Line

/-! Recover the retained coordinate in operator norm by a finite list
of exterior rows, with a prescribed accuracy on nearby real tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Recovery

open Filter Finset
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low)
open Network.Flow.Slot (Mass Line)
open Network.Flow.Joint.Change (exterior exterior_analytic)
open Calibration.High
open Registration

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "V" => (κ → ℝ)
local notation "W" => Table.Map X.F.Tone
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def history (m : ℕ) : Line E →L[ℝ] Line E :=
  ∑ i : Fin (m+1), Line.move ((i.val:ℤ)+1) (X.m.a • X.h.advance i.val)

def read (m : ℕ) (v : W) : E →L[ℝ] Line V :=
  (Line.move 0 (exterior X.F X.h X.o v)).comp ((history X m).comp Line.atom)

def retained (m : ℕ) (v : W) := (Stream.coordinate X.m).comp (read X m v)

theorem history_limit : Tendsto (history X) atTop (𝓝 (X.m.a • X.h.positive)) := by
  have h := (positive_sum X.h X.m.a).tendsto_sum_nat
  refine (h.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
  exact (Fin.sum_univ_eq_sum_range
    (fun i : ℕ => Line.move ((i:ℤ)+1) (X.m.a • X.h.advance i)) (m+1)).symm

theorem retained_limit : Tendsto (fun m => retained X m X.base) atTop (𝓝 X.m.Q) := by
  let A := (ContinuousLinearMap.compL ℝ E (Line V) U (Stream.coordinate X.m)).comp
    ((ContinuousLinearMap.compL ℝ E (Line E) (Line V) (Line.move 0 X.m.r)).comp
      ((ContinuousLinearMap.compL ℝ E (Line E) (Line E)).flip Line.atom))
  have h := (A.continuous.tendsto _).comp (history_limit X)
  change Tendsto (fun m => retained X m (X.F.slice X.o η.width)) _ _
  simp only [retained,read,← X.row]
  exact h

theorem nearby (m : ℕ) : ContinuousAt (retained X m) X.base := by
  let A := (ContinuousLinearMap.compL ℝ E (Line V) U (Stream.coordinate X.m)).comp
    (((ContinuousLinearMap.compL ℝ E (Line E) (Line V)).flip
      ((history X m).comp Line.atom)).comp (Line.move 0))
  exact A.continuous.continuousAt.comp (exterior_analytic X.F X.h X.o X.base).continuousAt

private theorem near {Y I : Type} [NormedAddCommGroup Y]
    {y : Y} {f : ℕ → I → Y} {x : I} [TopologicalSpace I]
    (ht : Tendsto (fun m => f m x) atTop (𝓝 y))
    (hc : ∀ m, ContinuousAt (f m) x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ v in 𝓝 x, ‖y - f m v‖ ≤ ε := by
  have hv := (ht.const_sub y).norm
  rw [sub_self,norm_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hε)] with m hm
  exact ((hc m).tendsto.const_sub y).norm.eventually_le_const hm

theorem close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ v in 𝓝 X.base, ‖X.m.Q - retained X m v‖ ≤ ε :=
  near (f := retained X) (x := X.base) (retained_limit X) (nearby X) hε

end Coupling.Recovery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
