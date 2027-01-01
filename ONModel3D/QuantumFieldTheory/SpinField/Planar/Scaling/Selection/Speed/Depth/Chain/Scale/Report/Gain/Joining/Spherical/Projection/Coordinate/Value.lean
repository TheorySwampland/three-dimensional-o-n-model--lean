module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Endpoint

/-! The retained vacuum coordinate is exactly the evaluation on
the reference magnetic sheet, including graphs with a letter at
the center. -/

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
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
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

open scoped RealInnerProductSpace
open Stress.Shear.Positive (vacuum)
open Uniqueness.Rank.Radial.Wall.Read (space)

variable (s : Spectrum Q Δ) (hp : 0 ≤ p)

theorem value_project (y : space Q Δ) :
    (radial s hp).value (X.m.π y) = ⟪vacuum K Δ,y⟫ := by
  rw [X.projection]
  change ⟪(unit s hp).val,(low Q Δ p).starProjection y⟫ = _
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (unit s hp).property]
  rfl

theorem atom_value (w : Local X.F u) :
    (radial s hp).value (X.m.Q (atom X.m.a η w)) = mass X X.base (atom X.m.a η w) := by
  have hl := ((radial s hp).value.continuous.tendsto _).comp (projected X w)
  have hK : Network.Mobius.Table.Kernels (𝓝 (0:Point 2)) (fun _ => K) K :=
    fun n i y y₀ hy hh => (X.valid.geometry.continuous n i y₀ hy).tendsto.comp hh
  have hs := symmetric X.valid.geometry.conformal
  have ht := ((translated X w).value hK (fun _ => hs) hs).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set (Point 2))))
  rw [read_atom,Acceleration.Graph.reference X.h.fit w.property.1]
  refine tendsto_nhds_unique hl (ht.congr' ?_)
  filter_upwards [punctured X w] with z hz
  rw [Function.comp_apply,value_project X s hp,Spectrum.vacuum_state,
    Network.Mobius.Table.inner_state X.valid.geometry.conformal Network.Mobius.Table.clean_one hz,
    map_one,one_mul]

theorem mass_eq (x : E) : (radial s hp).value (X.m.Q x) = mass X X.base x :=
  congrFun (atomic X (tested X (radial s hp).value)
    (tested_mass X X.base) (atom_value X s hp)) x

theorem empty :
    X.m.Q (Report.vacuum X.F u η) = (radial s hp).unit := by
  let w : Local X.F u :=
    ⟨Letter.Period.Magnetic.Placement.empty,Letter.Period.Magnetic.Placement.valid_empty X.F u⟩
  have he : count w.val.2 = 0 := by
    have : IsEmpty (Fin w.val.1) := inferInstanceAs (IsEmpty (Fin 0))
    rw [count,Finset.sum_of_isEmpty]
  have ha : atom X.m.a η w = Report.vacuum X.F u η := atom_unmarked _ _ _ he
  have ht : graphAt w.val = 1 := by
    have : IsEmpty (Diagram.Branch (form (kinds w.val))) := by
      rw [← Fintype.card_eq_zero_iff,Diagram.Forest.card_branch,endpoints_form]
      rfl
    rw [Acceleration.Graph.table,Mark.Tree.merge,prod_of_isEmpty]
  have h₁ : Related K Δ X.k X.m.a η (fun _ => True) (Report.vacuum X.F u η) 1 := by
    rw [← ha,← ht]
    exact .atom w trivial
  rw [(Acceleration.model X).evaluate h₁ (.inside Network.Mobius.Table.clean_one),
    ← Spectrum.vacuum_state,X.projection]
  apply Subtype.ext
  exact Submodule.starProjection_eq_self_iff.mpr (unit s hp).property

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
