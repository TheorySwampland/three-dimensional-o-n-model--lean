module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Vector.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time
import Mathlib.Tactic.Ring

/-! Positive energy of both null translations on the full physical
Hilbert space. No restriction to the magnetic sector is involved. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Lower.Surface (slice)
open Light.Plane (Hilbert nested_le time time_add)
open Recovery.Plane.Cone.Physical (translation translation_slice)
open Recovery.Plane.Cone.Ray (time_limit)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.Diamond.Domain (TubeAxis)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "T" => translation hν hW ht
local notation "τ" => time hν (nested_le U hW) ht

theorem physical_axis (v : ℝ) (hv : |v| ≤ 1) :
    ∃ A : TubeAxis (Hilbert hν (nested_le U hW) ht), ∀ s : ℝ,
      A.act s = (T).op (slice (s/2) (((v*(s/2):ℝ):ℂ)*Complex.I)) := by
  let V (s : ℝ) := (T).op (slice (s/2) (((v*(s/2):ℝ):ℂ)*Complex.I))
  let P (d : ℝ) := τ ((d:ℂ)*Complex.I)
  have hadd (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) : P (r+s) = P r * P s := by
    unfold P
    rw [Complex.ofReal_add,add_mul,time_add hν _ _ (by simpa using hr.le) (by simpa using hs.le)]
  refine axis_of_scalar V (fun s => (T).iso _) (scalar_boundary V P hadd
    (time_limit hν (nested_le U hW) ht) ?_)
  intro x y d hd
  obtain ⟨f,hf,he⟩ := heated_axis hν hW ht v hv x y hd
  refine ⟨f,hf,fun s => ?_⟩
  unfold V
  rw [he,translation_slice]
  rfl

theorem spectrum : Spectrum (translation hν hW ht) := by
  constructor
  · obtain ⟨A,hA⟩ := physical_axis hν hW ht 1 (by norm_num)
    refine ⟨A,fun s => ?_⟩
    rw [hA]
    congr 1
    simp [slice,ofSpaceTime,Complex.mul_re,Complex.mul_im]
  · obtain ⟨A,hA⟩ := physical_axis hν hW ht (-1) (by norm_num)
    refine ⟨A,fun s => ?_⟩
    rw [hA]
    congr 1
    simp [slice,ofSpaceTime,Complex.mul_re,Complex.mul_im]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
