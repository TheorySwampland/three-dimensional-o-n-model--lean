module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low
import Mathlib.Tactic.Positivity

/-! Only a singleton needs the triangular change of coordinates.
Take the scan in the chosen chart on each hemisphere and use
the zero operator on larger supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable (a : Patch.Outlet M K τ H s n)

def reading (i : Cell n) : N Graph →L[ℝ] U :=
  ((Stream.coordinate X.m).comp (a.read (Orientation.choose i))).comp
    (Reflected.side i).toContinuousLinearEquiv.toContinuousLinearMap

def lookup (T : Finset (Cell n)) : N Graph →L[ℝ] U :=
  if hi : ∃ i, T = {i} then reading X a hi.choose else 0

theorem lookup_one (i : Cell n) : lookup X a {i} = reading X a i := by
  have hi : ∃ j, ({i} : Finset (Cell n)) = {j} := ⟨i,rfl⟩
  rw [lookup,dite_eq_left hi,← Finset.singleton_inj.mp hi.choose_spec]

theorem lookup_single (i : Cell n) (z : N Graph) :
    lookup X a {i} z = Stream.coordinate X.m (a.read (Orientation.choose i) (Reflected.side i z)) := by
  rw [lookup_one]
  rfl

theorem lookup_mirror (T : Finset (Cell n)) (z : N Graph) :
    lookup X a (T.image Cell.mirror) (Reflected.reflect z) = lookup X a T z := by
  by_cases h : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := h
    rw [Finset.image_singleton,lookup_single,lookup_single,Orientation.choose_mirror,
      Reflected.side_mirror]
  have hh : ¬∃ i, T.image Cell.mirror = {i} := by
    rintro ⟨i,hi⟩
    refine h ⟨i.mirror,?_⟩
    have ht := congrArg (fun t : Finset (Cell n) => t.image Cell.mirror) hi
    simp only [Finset.image_image,show Cell.mirror ∘ Cell.mirror = (id : Cell n → Cell n)
      from funext Cell.mirror_mirror,Finset.image_id,Finset.image_singleton] at ht
    exact ht
  rw [lookup,dite_eq_right hh,lookup,dite_eq_right h]
  rfl

theorem lookup_bound (hτ : 0 < τ) (hH : 0 ≤ H) (T : Finset (Cell n)) :
    ‖lookup X a T‖ ≤ ‖Stream.coordinate X.m‖ * Patch.capCost M K τ H s := by
  have hc : 0 ≤ Patch.capCost M K τ H s :=
    mul_nonneg (Patch.ceiling_nonneg _ _ _ hH)
      (tsum_nonneg fun j => (Arm.budget_pos M hτ j).le)
  unfold lookup
  split
  · rename_i ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    let i := ht.choose
    let f := a.read (Orientation.choose i)
    have he := f.le_of_opNorm_le (a.bound _) (Reflected.side i z)
    rw [(Reflected.side i).norm_map] at he
    rw [mul_assoc]
    exact (Stream.coordinate X.m).le_opNorm_of_le he
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖(0 : U)‖ ≤ _
  rw [norm_zero]
  positivity

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
