module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Ride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Shift
import Mathlib.Tactic.Positivity

/-! Spatial shifts act on the same Hilbert space as the clock.
Their exact action follows first on finite preparations and then
on the entire sector by density and positive heat smoothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Ultra (vector)
open Ray (smooth)
open Position
open Recovery.Plane.Cone.Physical (pullback_action offset_bound)

open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

def shift (y : ℂ) : H →L[ℂ] H :=
  Light.Recover.pullback J (Position.displacement b U t y)

theorem embed_shift (y : ℂ) (x : H) :
    J (shift b hW ht y x) = Position.displacement b U t y (J x) := by
  refine pullback_action J _ (prepared_total b hV ht) ?_ x
  intro z hz
  obtain ⟨ξ,hξ,he⟩ := prepared_discrete b hW ht hz
  have hm := ride_discrete b (R := 2*‖y‖+1) (by positivity) (offset_bound t y) hξ
  obtain ⟨w,_,hw⟩ := discrete_prepared b hW ht hm
  refine ⟨w,?_⟩
  rw [← he,Position.displacement,motion_vector,hw]

theorem shift_zero : shift b hW ht 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  rw [embed_shift,displacement_zero]
  rfl

theorem shift_origin (y : ℂ) : shift b hW ht y Ω = Ω := by
  apply (J).injective
  rw [embed_shift,toWhole_origin,Position.displacement,motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext n
  exact transport_vacuum (b n) _

theorem shift_contract (y : ℂ) (x : H) : ‖shift b hW ht y x‖ ≤ ‖x‖ := by
  rw [← (J).norm_map (shift b hW ht y x),embed_shift,← (J).norm_map x]
  exact ((Position.displacement b U t y).le_of_opNorm_le (displacement_norm b U t y) _).trans_eq
    (one_mul _)

theorem embed_heat {s : ℝ} (hs : 0 < s) (x : H) :
    J (τ ((s:ℂ)*Complex.I) x) = smooth b U (count t s) (J x) :=
  toWhole_heat b hW ht hs x

/-- The physical shifts form a representation of spatial addition. -/
theorem shift_add (y z : ℂ) :
    shift b hW ht (y+z) = shift b hW ht y * shift b hW ht z := by
  have hs : 0 < (1 : ℝ) := zero_lt_one
  have hd : Dense (Set.range (τ (((1 : ℝ) : ℂ)*Complex.I) : H → H)) :=
    time_dense b (nested_le U hW) ht hs
  apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
  rintro _ ⟨x,rfl⟩
  apply (J).injective
  change J (shift b hW ht (y+z) (τ (((1 : ℝ) : ℂ)*Complex.I) x)) =
    J (shift b hW ht y (shift b hW ht z (τ (((1 : ℝ) : ℂ)*Complex.I) x)))
  simp only [embed_shift,embed_heat b hW ht hs]
  exact DFunLike.congr_fun (displacement_add_heat b ht y z hs) (J x)

/-- Physical spatial shifts commute with the closed upper-half-plane time evolution. -/
theorem shift_time (y : ℂ) {z : ℂ} (hz : 0 ≤ z.im) :
    Commute (shift b hW ht y) (τ z) := by
  refine clock_commute b (nested_le U hW) ht (fun s hs => ?_) hz
  show shift b hW ht y * τ ((s : ℂ)*Complex.I) =
    τ ((s : ℂ)*Complex.I) * shift b hW ht y
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  change J (shift b hW ht y (τ ((s : ℂ)*Complex.I) x)) =
    J (τ ((s : ℂ)*Complex.I) (shift b hW ht y x))
  simp only [embed_shift,embed_heat b hW ht hs]
  exact DFunLike.congr_fun (displacement_smooth b U t y (count t s)).eq (J x)

/-- A shift is an isometry, since the shift by the opposite displacement
is also a contraction. -/
theorem shift_iso (y : ℂ) : Isometry (shift b hW ht y) := by
  have he : shift b hW ht (-y) * shift b hW ht y = 1 := by
    rw [← shift_add,neg_add_cancel,shift_zero]
  have hn (x : H) : ‖shift b hW ht y x‖ = ‖x‖ := by
    refine le_antisymm (shift_contract b hW ht y x) ?_
    have hb := shift_contract b hW ht (-y) (shift b hW ht y x)
    change ‖(shift b hW ht (-y) * shift b hW ht y) x‖ ≤ ‖shift b hW ht y x‖ at hb
    simpa only [he,one_apply_eq_self] using hb
  apply Isometry.of_dist_eq
  intro x w
  rw [dist_eq_norm,dist_eq_norm,← map_sub,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical
end
