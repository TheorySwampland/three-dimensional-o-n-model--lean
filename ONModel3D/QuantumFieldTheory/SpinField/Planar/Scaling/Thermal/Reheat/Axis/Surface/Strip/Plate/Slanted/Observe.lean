module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Slanted.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Reflected
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Native
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Reflected

/-! # The forward copy is a horizontal time insertion after shearing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Slanted wide Transverse Horizontal)
open Light.Slab.Plate.Slanted (FullPath frame ordinaryStart transverseStart)
open Light.Slab.Tilt (Layer shear)
namespace Slanted

variable (β : Length.Band) {n : ℕ}
section
variable (E : Slanted n) (T b : ℕ+) (h : ℕ) (τ : ℤ)

def observe (x : Fin (h+1) → Layer n T b) : ℂ :=
  let u := E.column T b h τ x 0
  let v := E.column T b h τ x 1
  if E.rev then read β E.probe v u else read β E.probe u v

end

variable {T b : ℕ+} {h R i k : ℕ} {τ : ℤ} (E : Slanted n)

theorem native_observe (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (hz : ∀ z ∈ E.probe.region, 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : FullPath n T b) :
    observe β E T b h τ (Tilt.native n T b h i (shear n T (wide T) b x)) =
      forward β E T h R k (frame x (ordinaryStart τ h R k) (6*R)) := by
  have he (j : ℤ) (h₁ : 0 ≤ j) (h₂ : j ≤ 1) (z) (h : z ∈ E.probe.region) :=
    E.native_column ha hr hw x h₁ h₂ (hz z h)
  have h₀ := he 0 le_rfl zero_le_one
  simp only [add_zero] at h₀
  have h₁ := he 1 zero_le_one le_rfl
  unfold observe forward
  dsimp only
  split
  · exact read_congr β E.probe h₁ fun z h => h₀ z (E.probe.sites_subset_region h)
  · exact read_congr β E.probe h₀ fun z h => h₁ z (E.probe.sites_subset_region h)

theorem reflected_observe (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (hz : ∀ z ∈ E.probe.region, 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : FullPath n T b) :
    star (observe β E T b h τ (Tilt.reflected n T b h i (shear n T (wide T) b x))) =
      backward β E T h R k (frame x (transverseStart τ h R k) (h-8*R)) := by
  have he (j : ℤ) (h₁ : 0 ≤ j) (h₂ : j ≤ 1) (z) (h : z ∈ E.probe.region) :=
    E.reflected_column ha hr hw x h₁ h₂ (hz z h)
  have h₀ := he 0 le_rfl zero_le_one
  have h₁ := he 1 zero_le_one le_rfl
  simp only [Int.cast_zero,sub_zero] at h₀
  simp only [Int.cast_one,add_sub_cancel_right] at h₁
  cases hh : E.rev <;> simp [observe,backward,Transverse.value,hh,read_conjugate]
  all_goals apply congrArg (starRingEnd ℂ)
  · exact read_congr β E.probe h₀ fun z h => h₁ z (E.probe.sites_subset_region h)
  · exact read_congr β E.probe h₁ fun z h => h₀ z (E.probe.sites_subset_region h)

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
