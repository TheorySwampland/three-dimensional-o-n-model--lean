module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Restriction
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Spatial lattice symmetries act unitarily on the physical sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open Light.Plane (nested_le count)
open UniqueCFT.Geometry.Wedge (Motion)

variable (f : Flip)
    (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht

def restricted : H →L[ℂ] H := Light.Recover.pullback J (motion f b U)

theorem embed_restricted (x : H) :
    J (restricted f b hW ht x) = motion f b U (J x) := by
  refine Recovery.Plane.Cone.Physical.pullback_action J _ (prepared_total b (nested_le U hW) ht) ?_ x
  intro z hz
  obtain ⟨ξ, hξ, he⟩ := prepared_discrete b hW ht hz
  obtain ⟨y, _, hy⟩ := Cone.Physical.discrete_prepared b hW ht (ride_discrete f b hξ)
  refine ⟨y, ?_⟩
  rw [← he, motion_vector, hy]

theorem restricted_twice (x : H) :
    restricted f b hW ht (restricted f b hW ht x) = x := by
  apply (J).injective
  rw [embed_restricted, embed_restricted, motion_twice]

def shift : Motion H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (restricted f b hW ht).toLinearMap
      norm_map' x := by
        change ‖restricted f b hW ht x‖ = ‖x‖
        rw [← (J).norm_map (restricted f b hW ht x), embed_restricted, motion_norm_map, (J).norm_map] }
    (fun x => ⟨restricted f b hW ht x, restricted_twice f b hW ht x⟩)

theorem embed_shift (x : H) :
    J (shift f b hW ht x) = motion f b U (J x) :=
  embed_restricted f b hW ht x

theorem shift_twice (x : H) : shift f b hW ht (shift f b hW ht x) = x :=
  restricted_twice f b hW ht x

theorem shift_vacuum : shift f b hW ht Ω = Ω := by
  apply (J).injective
  rw [embed_shift, toWhole_origin, motion_vector, ride_vacuum]

theorem shift_time {z : ℂ} (hz : 0 ≤ z.im) :
    Commute (shift f b hW ht).toLinearIsometry.toContinuousLinearMap (τ z) := by
  refine Cone.Physical.clock_commute b (nested_le U hW) ht (fun s hs => ?_) hz
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  change J (shift f b hW ht (τ ((s : ℂ) * Complex.I) x)) =
    J (τ ((s : ℂ) * Complex.I) (shift f b hW ht x))
  simp only [embed_shift, toWhole_heat b hW ht hs]
  exact DFunLike.congr_fun (motion_smooth f b U (count t s)).eq (J x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
