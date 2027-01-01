module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Probe
import Mathlib.Tactic.Linarith

/-! Translate a fixed finite graph by a vanishing vector. For
all sufficiently small nonzero displacements every magnetic
point is strictly in the punctured radial chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Equator.Rigid (normalizedKernel)
open Acceleration.Graph (program program_succ unitStep listing)
open Network.Mobius (Ball Outer)
open Network.Mobius.Table (Converges Kit zoom stretch zoom_zero symmetric)
local notation "K" => normalizedKernel Q
local notation "r₀" => Network.Mobius.Table.unit

open Acceleration
open Acceleration.Graph (Related displace)
open Network.Mobius (Inner)
open Network.Mobius.Table (Clean clean_mono clean_push clean_finite)
local notation "graphAt" => Acceleration.Graph.table K Δ X.k X.F

theorem punctured (w : Local X.F u) :
    ∀ᶠ z in 𝓝[≠] (0 : Point 2), zoom Δ z 1 (graphAt w.val) ∈ Clean (Inner 0 1) := by
  obtain ⟨V,hv,hw⟩ := clean_finite (clean X w)
  have he : ∀ᶠ z in 𝓝[≠] (0 : Point 2), ∀ x ∈ V, z+x ∈ Inner 0 1 := by
    refine (eventually_all_finset V).mpr fun x hx => ?_
    have ht : Tendsto (fun z : Point 2 => z+x) (𝓝[≠] 0) (𝓝 x) :=
      by simpa only [id_eq,zero_add] using
        ((tendsto_id (x := 𝓝 (0 : Point 2))).add_const x).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set (Point 2))))
    have hu : IsOpen (Ball 0 1) :=
      isOpen_lt (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _)) continuous_const
    have hi : ∀ᶠ z in 𝓝[≠] (0 : Point 2), z+x ≠ 0 := by
      by_cases h : x = 0
      · subst x
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [add_zero]
        exact hz
      exact ht.eventually (isOpen_compl_singleton.mem_nhds h)
    exact hi.and (ht.eventually (hu.mem_nhds (hv hx)))
  filter_upwards [he] with z hz
  rw [zoom]
  refine clean_mono ?_ (clean_push _ (fun x _ y _ h => by simpa using h) hw)
  rintro _ ⟨x,hx,rfl⟩
  change z + (1:ℝ) • x ∈ Inner 0 1
  rw [one_smul]
  exact hz x hx

theorem translated (w : Local X.F u) :
    Converges (𝓝 (0:Point 2)) (fun z => zoom Δ z 1 (graphAt w.val))
      (graphAt w.val) (Ball 0 1) := by
  have ht := (Converges.const (l := 𝓝 (0:Point 2)) (clean X w)).zoom
    (tendsto_id (α := Point 2) (x := 𝓝 0)) (tendsto_const_nhds (x := (1:ℝ)))
      (tendsto_const_nhds (x := Δ)) one_pos
  simpa only [zoom_zero,Flow.stretch_one,id_eq,zero_add,one_smul,Set.image_id'] using ht

theorem move_related (w : Local X.F u) :
    ∀ᶠ z in 𝓝 (0:Point 2), Related K Δ X.k X.m.a η (fun _ => True)
      (Shift.move z (atom X.m.a η w)) (zoom Δ z 1 (graphAt w.val)) := by
  have he : ∀ᶠ z in 𝓝 (0:Point 2), ∀ i, ‖(w.val.2 i).center‖ +
      X.F.protect * (w.val.2 i).last B < u-‖z‖ := by
    refine eventually_all.mpr fun i => ?_
    refine (tendsto_const_nhds.sub (continuous_norm.tendsto _)).eventually_const_lt ?_
    rw [norm_zero,sub_zero]
    exact w.property.2.2 i
  filter_upwards [he] with z hz
  have ht : (Shift.label z w).val = Letter.Period.Magnetic.Placement.translate z w.val :=
    ite_eq_left (Shift.valid w.property hz)
  have hc : count (Shift.label z w).val.2 = count w.val.2 := by
    rw [ht]
    simp only [count,Letter.Period.Magnetic.Placement.translate,Function.comp_apply,
      Letter.Period.Magnetic.Placement.marks_shift]
    rfl
  have hm : Shift.move z (atom X.m.a η w) = atom X.m.a η (Shift.label z w) := by
    rw [atom,atom,map_smul,Shift.point_move,hc]
  rw [hm,← displace X.h.fit w.property.1,← ht]
  exact .atom _ trivial

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
