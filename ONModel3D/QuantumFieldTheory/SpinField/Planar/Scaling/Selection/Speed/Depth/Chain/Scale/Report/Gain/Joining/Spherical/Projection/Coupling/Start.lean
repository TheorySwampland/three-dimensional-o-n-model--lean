module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Inject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Block

/-! The physical starting vector places each actual microscopic
letter at its own support. Larger support coordinates vanish exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

open Pressure.Grid (canvas put Body)
open Finset

variable (δ : ℝ) {a : ℝ} (ha : 0 ≤ a)

def start : (Cell n → U) →L[ℝ] Body n ha W :=
  ∑ i : Cell n, (put ha {i}).comp ((initial j g he l i δ).comp (ContinuousLinearMap.proj i))

theorem start_apply (x : Cell n → U) :
    start j g he l δ ha x = ∑ i, put ha {i} (initial j g he l i δ (x i)) := by
  rw [start,_root_.sum_apply]
  rfl

theorem start_single (x : Cell n → U) :
    (canvas n ha).atSet ℝ (fun _ => W) {i} (start j g he l δ ha x) =
      initial j g he l i δ (x i) := by
  rw [start_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact (canvas n ha).at_inject ℝ _ {i} ((canvas n ha).point i) _
  exact fun k _ hk => (canvas n ha).at_other ℝ _
    (fun h => hk (singleton_inj.mp h.symm)) _

theorem start_many (x : Cell n → U) {T : Finset (Cell n)} (h : ∀ i, T ≠ {i}) :
    (canvas n ha).atSet ℝ (fun _ => W) T (start j g he l δ ha x) = 0 := by
  rw [start_apply,map_sum]
  exact sum_eq_zero fun i _ => (canvas n ha).at_other ℝ _ (h i) _

theorem start_mem (x : Cell n → U) (h : Visible j g he δ)
    (S : low Q Δ p →L[ℝ] Mass X.F u)
    (P : Finset (Cell n) → N Graph →L[ℝ] low Q Δ p) (T : Finset (Cell n)) :
    (canvas n ha).atSet ℝ (fun _ => W) T (start j g he l δ ha x) ∈
      compatible M X.m.a δ η (l.pitch g) S P T := by
  by_cases ht : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := ht
    rw [start_single]
    exact initial_mem j g he l i S P _ (h.exact_letter ..)
  rw [start_many j g he l δ ha x (fun i he => ht ⟨i,he⟩)]
  exact Submodule.zero_mem _

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
