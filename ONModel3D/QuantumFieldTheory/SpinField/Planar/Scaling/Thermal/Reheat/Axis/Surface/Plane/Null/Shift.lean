module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Translate
import Mathlib.Tactic.FinCases
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Light
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action

/-! Exchange thermal spatial coordinates and obtain smoothness in both after heating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Loop.Time
open Equator.Plane (place)
open Equator.Plane.Bridge (place_zero)
open Light.Plane (nested_le)
open Lower.Symmetry.Flip (swap)
open Recovery.Plane.Cone.Position (offset)
open Cone Speed

private theorem offset_swap (t : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    offset t (swap.plane z) n = swap.site (offset t z n) := by
  funext i
  fin_cases i <;> rfl

variable (b : ℕ → Band)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

private theorem transport_swap (β : Band) (d : UniqueCFT.Entropy.Sweep.Site) (x : Whole β) :
    Symmetry.unitary swap β (Position.transport β d x) =
      Position.transport β (swap.site d) (Symmetry.unitary swap β x) := by
  have h := DFunLike.congr_fun (Symmetry.spatial_flip β (place d) (place_zero d))
    (Symmetry.unitary swap β x)
  rw [Symmetry.flip_apply_unitary] at h
  exact h

private theorem displacement_swap (U : Ultrafilter ℕ) (t : ℕ → ℝ) (z : ℂ) :
    Symmetry.motion swap b U * Position.displacement b U t z =
      Position.displacement b U t (swap.plane z) * Symmetry.motion swap b U := by
  apply Light.Ultra.operator_ext U
  intro ξ
  simp only [Position.displacement, mul_apply_eq_comp,
    Position.motion_vector, Symmetry.motion_vector]
  apply congrArg (Light.Ultra.vector U)
  apply Subtype.ext
  funext n
  simp only [Position.ride_apply, Symmetry.ride_apply, offset_swap]
  exact transport_swap (b n) _ _

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "S" => Symmetry.shift swap b hW ht

theorem swap_shift (z : ℂ) (x : H) :
    S (Physical.shift b hW ht z x) = Physical.shift b hW ht (swap.plane z) (S x) := by
  apply (toWhole b hW ht).injective
  rw [Symmetry.embed_shift, Physical.embed_shift, Physical.embed_shift,
    Symmetry.embed_shift]
  exact DFunLike.congr_fun (displacement_swap b U t z) _

/-- The physical spatial swap exchanges the two spatial components of each
translation and leaves its time component fixed. -/
theorem swap_translation (s : ℝ) (z : ℂ) (x : H) :
    S ((Physical.translation b hW ht).op (Lower.Surface.slice s z) x) =
      (Physical.translation b hW ht).op (Lower.Surface.slice s (swap.plane z)) (S x) := by
  simp only [Physical.translation_slice, mul_apply_eq_comp]
  rw [swap_shift]
  have hs := DFunLike.congr_fun (Symmetry.shift_time swap b hW ht (z := (s : ℂ)) (by simp)).eq x
  exact congrArg (Physical.shift b hW ht (swap.plane z)) hs

end

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Complex
open Length (Band)
open Equator.Loop.Time
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Light.Plane (nested_le)
open Cone.Physical (shift shift_zero shift_add shift_time shift_iso translation translation_slice)
open Radial (Plane Shifts)
open Equator.Rigid.Special.Axis.Divergence.Field (shift_smooth)
open Local (cool)
open Turn (Event)
open Margin (location)
open Lower.Symmetry.Flip (swap)
open scoped Topology ContDiff InnerProductSpace

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht

/-- The translation of the time-zero plane by a real vector. -/
def plane (y : Plane) : H →L[ℂ] H := shift b hW ht (Slice.chart y)

theorem plane_add (y z : Plane) : plane b hW ht (y+z) = plane b hW ht y * plane b hW ht z := by
  have h : Slice.chart (y+z) = Slice.chart y + Slice.chart z := by
    apply Complex.ext <;> simp [Slice.chart]
  rw [plane,h,shift_add]
  rfl

theorem plane_zero : plane b hW ht 0 = 1 := by
  have h : Slice.chart 0 = 0 := by apply Complex.ext <;> simp [Slice.chart]
  rw [plane,h,shift_zero]

theorem plane_star (y : Plane) : star (plane b hW ht y) = plane b hW ht (-y) := by
  have hi : ∀ x z, ⟪plane b hW ht y x,plane b hW ht y z⟫_ℂ = ⟪x,z⟫_ℂ := by
    let e : H →ₗᵢ[ℂ] H := ⟨(plane b hW ht y).toLinearMap,fun x => by
      have := (shift_iso b hW ht (Slice.chart y)).dist_eq x 0
      rwa [map_zero,dist_zero_right,dist_zero_right] at this⟩
    exact e.inner_map_map
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x z
  rw [← hi]
  have h := DFunLike.congr_fun (plane_add b hW ht y (-y)) x
  rw [add_neg_cancel,plane_zero] at h
  exact congrArg (fun u => ⟪u,plane b hW ht y z⟫_ℂ) h.symm

private theorem imaginary_smooth {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ fun s : ℝ => shift b hW ht ((s:ℂ)*I) * cool τ d := by
  obtain ⟨A,hA⟩ := physical_axis b hW ht 1 (by simp)
  obtain ⟨B,hB⟩ := physical_axis b hW ht (-1) (by simp)
  refine shift_smooth (probe_clock b (nested_le U hW) ht) (L := fun s : ℝ => shift b hW ht ((s:ℂ)*I))
    (fun a b => ?_) ?_ (fun a z hz => shift_time b hW ht _ hz) A B (fun s => ?_) (fun s => ?_) hd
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
    ContDiff ℝ ∞ fun s : ℝ => shift b hW ht (s:ℂ) * cool τ d := by
  let S : H →L[ℂ] H := (Speed.Symmetry.shift swap b hW ht).toLinearIsometry.toContinuousLinearMap
  have he (s : ℝ) : shift b hW ht (s:ℂ) * cool τ d =
      S * (shift b hW ht ((s:ℂ)*I) * cool τ d) * S := by
    have hs : swap.plane ((s:ℂ)*I) = s := by
      apply Complex.ext <;> simp [Lower.Symmetry.Flip.plane]
    have hc := (Speed.Symmetry.shift_time swap b hW ht (z := (d:ℂ)*I) (by simpa using hd.le)).eq
    ext x
    change shift b hW ht (s:ℂ) (τ ((d:ℂ)*I) x) =
      Speed.Symmetry.shift swap b hW ht (shift b hW ht ((s:ℂ)*I) (τ ((d:ℂ)*I) (Speed.Symmetry.shift swap b hW ht x)))
    rw [swap_shift,hs]
    refine congrArg (shift b hW ht (s:ℂ)) ?_
    have h₁ := DFunLike.congr_fun hc (Speed.Symmetry.shift swap b hW ht x)
    change Speed.Symmetry.shift swap b hW ht (τ ((d:ℂ)*I) (Speed.Symmetry.shift swap b hW ht x)) =
      τ ((d:ℂ)*I) (Speed.Symmetry.shift swap b hW ht (Speed.Symmetry.shift swap b hW ht x)) at h₁
    rw [h₁,Speed.Symmetry.shift_twice]
  simp only [he]
  exact (contDiff_const.mul (imaginary_smooth b hW ht hd)).mul contDiff_const

theorem shifts : Shifts τ (plane b hW ht) where
  zero := plane_zero b hW ht
  add := plane_add b hW ht
  adjoint := plane_star b hW ht
  clock y _ hz := shift_time b hW ht _ hz
  smooth := by
    refine Fin.forall_fin_two.mpr ⟨fun d hd => ?_,fun d hd => ?_⟩
    · have h (s : ℝ) : plane b hW ht (EuclideanSpace.single 0 s) = shift b hW ht ((s:ℂ)*I) :=
        congrArg (shift b hW ht) (by apply Complex.ext <;> simp [Slice.chart])
      simp only [h]
      exact imaginary_smooth b hW ht hd
    · have h (s : ℝ) : plane b hW ht (EuclideanSpace.single 1 s) = shift b hW ht (s:ℂ) :=
        congrArg (shift b hW ht) (by apply Complex.ext <;> simp [Slice.chart])
      simp only [h]
      exact real_smooth b hW ht hd

theorem translate_op (p : Event) : Radial.translate τ (plane b hW ht) p =
    (translation b hW ht).op (location 0 p) := by
  have h : location 0 p = Lower.Surface.slice p.1 (Slice.chart p.2) := by
    simp [location,Lower.Surface.slice,Slice.chart]
  rw [h,translation_slice]
  have hc := (shifts b hW ht).clock p.2 (z := (p.1:ℂ)) (by simp)
  exact hc.eq.symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null
end
