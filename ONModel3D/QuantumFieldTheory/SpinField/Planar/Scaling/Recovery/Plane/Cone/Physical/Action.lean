module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Clock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time toWhole count)
open Cone.Position (displacement_add_heat displacement_smooth)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht

/-- The physical shifts form a representation of spatial addition. -/
theorem shift_add (y z : ℂ) :
    shift hν hW ht (y+z) = shift hν hW ht y * shift hν hW ht z := by
  have hs : 0 < (1 : ℝ) := zero_lt_one
  have hd : Dense (Set.range (τ (((1 : ℝ) : ℂ)*Complex.I) : H → H)) :=
    Light.Plane.time_dense hν (nested_le U hW) ht hs
  apply ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span)
  rintro _ ⟨x,rfl⟩
  apply (J).injective
  change J (shift hν hW ht (y+z) (τ (((1 : ℝ) : ℂ)*Complex.I) x)) =
    J (shift hν hW ht y (shift hν hW ht z (τ (((1 : ℝ) : ℂ)*Complex.I) x)))
  simp only [embed_shift,embed_heat hν hW ht hs]
  exact DFunLike.congr_fun (displacement_add_heat hν ht y z hs) (J x)

/-- Physical spatial shifts commute with the closed upper-half-plane time evolution. -/
theorem shift_time (y : ℂ) {z : ℂ} (hz : 0 ≤ z.im) :
    Commute (shift hν hW ht y) (τ z) := by
  refine clock_commute hν (nested_le U hW) ht (fun s hs => ?_) hz
  show shift hν hW ht y * τ ((s : ℂ)*Complex.I) =
    τ ((s : ℂ)*Complex.I) * shift hν hW ht y
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  change J (shift hν hW ht y (τ ((s : ℂ)*Complex.I) x)) =
    J (τ ((s : ℂ)*Complex.I) (shift hν hW ht y x))
  simp only [embed_shift,embed_heat hν hW ht hs]
  exact DFunLike.congr_fun (displacement_smooth hν U t y (count t s)).eq (J x)

/-- A shift is an isometry, since the shift by the opposite displacement
is also a contraction. -/
theorem shift_iso (y : ℂ) : Isometry (shift hν hW ht y) := by
  have he : shift hν hW ht (-y) * shift hν hW ht y = 1 := by
    rw [← shift_add,neg_add_cancel,shift_zero]
  have hn (x : H) : ‖shift hν hW ht y x‖ = ‖x‖ := by
    refine le_antisymm (shift_contract hν hW ht y x) ?_
    have hb := shift_contract hν hW ht (-y) (shift hν hW ht y x)
    change ‖(shift hν hW ht (-y) * shift hν hW ht y) x‖ ≤ ‖shift hν hW ht y x‖ at hb
    simpa only [he,one_apply_eq_self] using hb
  apply Isometry.of_dist_eq
  intro x w
  rw [dist_eq_norm,dist_eq_norm,← map_sub,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
