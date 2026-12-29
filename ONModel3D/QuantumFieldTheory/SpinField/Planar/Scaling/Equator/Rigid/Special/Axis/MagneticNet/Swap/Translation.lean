module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Exchange.Spatial
import Mathlib.Tactic.FinCases

/-! The actual spatial swap intertwines physical spacetime translations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane (place)
open Equator.Plane.Bridge (place_zero)
open Light.Plane (Whole Hilbert nested_le toWhole)
open Lower.Symmetry.Flip (swap)
open Recovery.Plane.Cone

private theorem offset_swap (t : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    Position.offset t (swap.plane z) n = swap.site (Position.offset t z n) := by
  funext i
  fin_cases i <;> rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

private theorem transport_swap (d : UniqueCFT.Entropy.Sweep.Site) (x : Whole ν) :
    swap.unitary hν (Position.transport hν d x) =
      Position.transport hν (swap.site d) (swap.unitary hν x) := by
  have h := DFunLike.congr_fun (Lower.Corner.spatial_flip hν (place d) (place_zero d))
    (swap.unitary hν x)
  rw [Lower.Corner.flip_apply_unitary] at h
  exact h

private theorem displacement_swap (U : Ultrafilter ℕ) (t : ℕ → ℝ) (z : ℂ) :
    swap.motion hν U * Position.displacement hν U t z =
      Position.displacement hν U t (swap.plane z) * swap.motion hν U := by
  apply Light.Ultra.operator_ext U
  intro ξ
  simp only [Position.displacement, mul_apply_eq_comp,
    Position.motion_vector, Lower.Symmetry.Flip.motion_vector]
  apply congrArg (Light.Ultra.vector U)
  apply Subtype.ext
  funext n
  simp only [Position.ride_apply, Lower.Symmetry.Flip.ride_apply, offset_swap]
  exact transport_swap hν _ _

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "S" => swap.shift hν hW ht

private theorem swap_shift (z : ℂ) (x : H) :
    S (Physical.shift hν hW ht z x) = Physical.shift hν hW ht (swap.plane z) (S x) := by
  apply (toWhole hν hW ht).injective
  rw [Lower.Symmetry.Flip.embed_shift, Physical.embed_shift, Physical.embed_shift,
    Lower.Symmetry.Flip.embed_shift]
  exact DFunLike.congr_fun (displacement_swap hν U t z) _

/-- The physical spatial swap exchanges the two spatial components of each
translation and leaves its time component fixed. -/
theorem swap_translation (s : ℝ) (z : ℂ) (x : H) :
    S ((Physical.translation hν hW ht).op (Lower.Surface.slice s z) x) =
      (Physical.translation hν hW ht).op (Lower.Surface.slice s (swap.plane z)) (S x) := by
  simp only [Physical.translation_slice, mul_apply_eq_comp]
  rw [swap_shift]
  have hs := DFunLike.congr_fun (swap.shift_time hν hW ht (z := (s : ℂ)) (by simp)).eq x
  exact congrArg (Physical.shift hν hW ht (swap.plane z)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
