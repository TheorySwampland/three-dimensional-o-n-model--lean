module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Light
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Translation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Translation

/-! The plane translations of the physical space. They commute with the clock
and are smooth in norm after heat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter MeasureTheory StatisticalMechanics Complex
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)
open Recovery.Plane.Cone.Physical (shift shift_zero shift_add shift_time shift_iso translation translation_slice)
open Radial (Plane Shifts)
open Local (cool)
open Lower.Symmetry.Flip (swap)
open scoped Topology ContDiff InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht

/-- The translation of the time-zero plane by a real vector. -/
@[expose] def plane (y : Plane) : H →L[ℂ] H := shift hν hW ht (Slice.chart y)

theorem plane_add (y z : Plane) : plane hν hW ht (y+z) = plane hν hW ht y * plane hν hW ht z := by
  have h : Slice.chart (y+z) = Slice.chart y + Slice.chart z := by
    apply Complex.ext <;> simp [Slice.chart]
  rw [plane,h,shift_add]
  rfl

theorem plane_zero : plane hν hW ht 0 = 1 := by
  have h : Slice.chart 0 = 0 := by apply Complex.ext <;> simp [Slice.chart]
  rw [plane,h,shift_zero]

theorem plane_star (y : Plane) : star (plane hν hW ht y) = plane hν hW ht (-y) := by
  have hi : ∀ x z, ⟪plane hν hW ht y x,plane hν hW ht y z⟫_ℂ = ⟪x,z⟫_ℂ := by
    let e : H →ₗᵢ[ℂ] H := ⟨(plane hν hW ht y).toLinearMap,fun x => by
      have := (shift_iso hν hW ht (Slice.chart y)).dist_eq x 0
      rwa [map_zero,dist_zero_right,dist_zero_right] at this⟩
    exact e.inner_map_map
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x z
  rw [← hi]
  have h := DFunLike.congr_fun (plane_add hν hW ht y (-y)) x
  rw [add_neg_cancel,plane_zero] at h
  exact congrArg (fun u => ⟪u,plane hν hW ht y z⟫_ℂ) h.symm

theorem time_clock : Probe.Clock τ Ω where
  unit := Light.Plane.origin_norm hν (nested_le U hW) ht
  zero := Light.Plane.time_zero hν (nested_le U hW) ht
  add hz hw := Light.Plane.time_add hν (nested_le U hW) ht hz hw
  adjoint hz := Light.Plane.time_star hν (nested_le U hW) ht hz
  fixed hz := Light.Plane.time_origin hν (nested_le U hW) ht hz
  bound hz := Light.Plane.time_norm hν (nested_le U hW) ht hz
  strong x := Light.Plane.time_continuous hν (nested_le U hW) ht x
  orbit x := ((Lower.Surface.clockAxis hν (nested_le U hW) ht).upper x).1

private theorem imaginary_smooth {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ fun s : ℝ => shift hν hW ht ((s:ℂ)*I) * cool τ d := by
  obtain ⟨A,hA⟩ := MagneticNet.Null.physical_axis hν hW ht 1 (by simp)
  obtain ⟨B,hB⟩ := MagneticNet.Null.physical_axis hν hW ht (-1) (by simp)
  refine shift_smooth (time_clock hν hW ht) (L := fun s : ℝ => shift hν hW ht ((s:ℂ)*I))
    (fun a b => ?_) ?_ (fun a z hz => shift_time hν hW ht _ hz) A B (fun s => ?_) (fun s => ?_) hd
  · rw [← shift_add]
    congr 1
    push_cast
    ring
  · simp only [Complex.ofReal_zero,zero_mul,shift_zero]
  · rw [hA,translation_slice]
    congr 3
    push_cast
    ring
  · rw [hB,translation_slice]
    congr 3
    push_cast
    ring

private theorem real_smooth {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ fun s : ℝ => shift hν hW ht (s:ℂ) * cool τ d := by
  let S : H →L[ℂ] H := (swap.shift hν hW ht).toLinearIsometry.toContinuousLinearMap
  have he (s : ℝ) : shift hν hW ht (s:ℂ) * cool τ d =
      S * (shift hν hW ht ((s:ℂ)*I) * cool τ d) * S := by
    have hs : swap.plane ((s:ℂ)*I) = s := by
      apply Complex.ext <;> simp [Lower.Symmetry.Flip.plane]
    have hc := (swap.shift_time hν hW ht (z := (d:ℂ)*I) (by simpa using hd.le)).eq
    ext x
    change shift hν hW ht (s:ℂ) (τ ((d:ℂ)*I) x) =
      swap.shift hν hW ht (shift hν hW ht ((s:ℂ)*I) (τ ((d:ℂ)*I) (swap.shift hν hW ht x)))
    rw [MagneticNet.swap_shift,hs]
    refine congrArg (shift hν hW ht (s:ℂ)) ?_
    have h₁ := DFunLike.congr_fun hc (swap.shift hν hW ht x)
    change swap.shift hν hW ht (τ ((d:ℂ)*I) (swap.shift hν hW ht x)) =
      τ ((d:ℂ)*I) (swap.shift hν hW ht (swap.shift hν hW ht x)) at h₁
    rw [h₁,Lower.Symmetry.Flip.shift_twice]
  simp only [he]
  exact (contDiff_const.mul (imaginary_smooth hν hW ht hd)).mul contDiff_const

theorem shifts : Shifts τ (plane hν hW ht) where
  zero := plane_zero hν hW ht
  add := plane_add hν hW ht
  adjoint := plane_star hν hW ht
  clock y _ hz := shift_time hν hW ht _ hz
  smooth := by
    refine Fin.forall_fin_two.mpr ⟨fun d hd => ?_,fun d hd => ?_⟩
    · have h (s : ℝ) : plane hν hW ht (EuclideanSpace.single 0 s) = shift hν hW ht ((s:ℂ)*I) :=
        congrArg (shift hν hW ht) (by apply Complex.ext <;> simp [Slice.chart])
      simp only [h]
      exact imaginary_smooth hν hW ht hd
    · have h (s : ℝ) : plane hν hW ht (EuclideanSpace.single 1 s) = shift hν hW ht (s:ℂ) :=
        congrArg (shift hν hW ht) (by apply Complex.ext <;> simp [Slice.chart])
      simp only [h]
      exact real_smooth hν hW ht hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
