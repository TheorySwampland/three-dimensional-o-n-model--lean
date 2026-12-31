module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Realize
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Geometry

/-! The spatial coordinate involution preserves the affine
translation law and transports every open spacetime algebra. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Set
open Equator.Rigid.Special.Axis.MagneticNet
open Equator.Rigid.Special.Axis.MagneticNet.Swap (exchange exchange_slice isOpen_exchange exchange_section)
open UniqueCFT.Geometry.Wedge
open Lower.Surface (slice slice_eq sectionAt field stage conjugate_field_le field_le stage_le)
open Lower.Symmetry.Flip (swap)
open Cone.Physical (translation translation_time)
open Light.Plane (nested_le)

variable {χ : ℕ → Band} {U₀ : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {ht : Tendsto t U₀ atTop}

local notation "T" => translation χ hW ht
local notation "M" => localNet χ (nested_le U₀ hW) ht
local notation "Ω" => origin χ (nested_le U₀ hW) ht
local notation "C" => time χ (nested_le U₀ hW) ht
local notation "B" => Speed.Symmetry.shift swap χ hW ht

private theorem stage_image (s : ℝ) (U : Set Point) :
    conjugate B (stage T M s (sectionAt s U)) =
      stage T M s (sectionAt s (exchange '' U)) := by
  let V := UniqueCFT.Modular.Table.translation T (slice s 0)
  have hc : B * V = V * B := by
    ext x
    change B ((T).op (slice s 0) x) = (T).op (slice s 0) (B x)
    rw [translation_time]
    exact DFunLike.congr_fun (Speed.Symmetry.shift_time swap χ hW ht (z := (s : ℂ)) (by simp)).eq x
  change conjugate B (conjugate V (M (sectionAt s U))) =
    conjugate V (M (sectionAt s (exchange '' U)))
  rw [← conjugate_mul, hc, conjugate_mul, Speed.Symmetry.image swap χ hW ht, exchange_section]

theorem swap_image (g : Physical.Frame Ω M T C) (U : Set Point) (hu : IsOpen U) :
    conjugate B (g.model.net.alg U) = g.model.net.alg (exchange '' U) := by
  change conjugate B (field T M (interior U)) = field T M (interior (exchange '' U))
  rw [hu.interior_eq, (isOpen_exchange hu).interior_eq]
  refine le_antisymm (conjugate_field_le.mpr ?_) (field_le.mpr ?_)
  · intro s
    rw [stage_image s U]
    exact stage_le T M s _
  · intro s
    rw [← stage_image s U]
    exact conjugate_mono _ (stage_le T M s U)

theorem swap_implements (g : Physical.Frame Ω M T C) :
    Shear.Implements g.model T exchange B where
  vacuum := Speed.Symmetry.shift_vacuum swap χ hW ht
  translate p x := by
    obtain ⟨s, z, rfl⟩ : ∃ s z, slice s z = p := ⟨UniqueCFT.Geometry.Pulse.time p, UniqueCFT.Geometry.Pulse.position p, slice_eq p⟩
    rw [exchange_slice]
    exact Null.swap_translation χ hW ht s z x
  image := swap_image g
  open_map _ := isOpen_exchange

theorem swap_square : B * B = 1 := by
  apply LinearIsometryEquiv.ext
  exact Speed.Symmetry.shift_twice swap χ hW ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
