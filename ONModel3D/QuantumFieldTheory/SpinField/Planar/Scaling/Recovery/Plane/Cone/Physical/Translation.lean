module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Slice
public import UniqueCFT.Geometry.Wedge.Translation
import Mathlib.Tactic.Ring

/-! Package the real time evolution and the physical spatial shifts
as one strongly continuous spacetime translation representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time origin)
open UniqueCFT.Geometry
open Wedge (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "H" => Hilbert hν hV ht
local notation "τ" => time hν hV ht
local notation "Ω" => origin hν hV ht

private theorem time_zero_point : Pulse.time (0 : Point) = 0 := by simp [Pulse.time]

private theorem position_zero_point : Pulse.position (0 : Point) = 0 := by
  apply Complex.ext <;> simp [Pulse.position]

private theorem time_add_point (p q : Point) : Pulse.time (p+q) = Pulse.time p+Pulse.time q := by
  simp [Pulse.time]
  ring

private theorem position_add_point (p q : Point) :
    Pulse.position (p+q) = Pulse.position p+Pulse.position q := by
  apply Complex.ext <;> simp [Pulse.position,Complex.add_re,Complex.add_im]
  ring

private theorem real_time_iso (s : ℝ) : Isometry (τ (s:ℂ)) := by
  have hnorm (r : ℝ) (x : H) : ‖τ (r:ℂ) x‖ ≤ ‖x‖ := by
    exact ((τ (r:ℂ)).le_of_opNorm_le (Light.Plane.time_norm hν hV ht (by simp)) x).trans_eq
      (one_mul _)
  have hinv : τ ((-s:ℝ):ℂ)*τ (s:ℂ) = 1 := by
    rw [← Light.Plane.time_add hν hV ht (by simp) (by simp),← Complex.ofReal_add,
      neg_add_cancel,Complex.ofReal_zero,Light.Plane.time_zero]
  have h (x : H) : ‖τ (s:ℂ) x‖ = ‖x‖ := by
    apply le_antisymm (hnorm s x)
    have hb := hnorm (-s) (τ (s:ℂ) x)
    change ‖(τ ((-s:ℝ):ℂ)*τ (s:ℂ)) x‖ ≤ ‖τ (s:ℂ) x‖ at hb
    simpa only [hinv,one_apply_eq_self] using hb
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,h]

/-- The spacetime translation on the same physical space as time and heat. -/
def translation : Wedge.Translation H where
  op p := shift hν hW ht (Pulse.position p) * τ (Pulse.time p)
  zero := by
    rw [position_zero_point,time_zero_point,Complex.ofReal_zero,shift_zero,Light.Plane.time_zero,
      one_mul]
  add p q := by
    rw [position_add_point,time_add_point,Complex.ofReal_add,shift_add,
      Light.Plane.time_add hν hV ht (by simp) (by simp)]
    have h := shift_time hν hW ht (Pulse.position q) (z := (Pulse.time p : ℂ)) (by simp)
    simp only [mul_assoc]
    rw [← mul_assoc (shift hν hW ht (Pulse.position q)) (τ (Pulse.time p)), h.eq, mul_assoc]
  iso p := by
    exact (shift_iso hν hW ht (Pulse.position p)).comp (real_time_iso hν hW ht (Pulse.time p))
  strong x := by
    have hp : Tendsto Pulse.position (𝓝 (0:Point)) (𝓝 0) := by
      simpa only [position_zero_point] using Pulse.continuous_position.tendsto (0:Point)
    have ht' : Tendsto (fun p : Point => (Pulse.time p : ℂ)) (𝓝 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun p => by simp⟩
      have hc := Complex.continuous_ofReal.comp Pulse.continuous_time
      simpa only [Function.comp_def,time_zero_point,Complex.ofReal_zero] using hc.tendsto (0:Point)
    have hs : Tendsto (fun p : Point => shift hν hW ht (Pulse.position p) x) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def,shift_zero,one_apply_eq_self] using
        (shift_strong hν hW ht x).tendsto.comp hp
    have hr : Tendsto (fun p : Point => τ (Pulse.time p) x) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def,Light.Plane.time_zero,one_apply_eq_self] using
        ((Light.Plane.time_continuous hν hV ht x) 0 (by simp)).tendsto.comp ht'
    change Tendsto (fun p : Point => shift hν hW ht (Pulse.position p) (τ (Pulse.time p) x))
      (𝓝 0) (𝓝 (shift hν hW ht (Pulse.position 0) (τ (Pulse.time 0) x)))
    rw [position_zero_point,time_zero_point,Complex.ofReal_zero,Light.Plane.time_zero,
      shift_zero,one_apply_eq_self]
    have h := (tendsto_iff_dist_tendsto_zero.mp hr).add (tendsto_iff_dist_tendsto_zero.mp hs)
    rw [zero_add] at h
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h)
    have hb := dist_triangle (shift hν hW ht (Pulse.position p) (τ (Pulse.time p) x))
      (shift hν hW ht (Pulse.position p) x) x
    rw [(shift_iso hν hW ht (Pulse.position p)).dist_eq] at hb
    exact hb

theorem translation_slice (s : ℝ) (y : ℂ) :
    (translation hν hW ht).op (Lower.Surface.slice s y) = shift hν hW ht y * τ s := by
  have hs : Lower.Surface.slice s y = Pulse.atTime s y := by
    simp [Lower.Surface.slice,Pulse.atTime,Pulse.plane,Pulse.timeVector,Wedge.ofSpaceTime,sub_eq_add_neg]
  rw [hs]
  simp only [translation,Pulse.position_atTime,Pulse.time_atTime]

theorem translation_vacuum (p : Point) : (translation hν hW ht).op p Ω = Ω := by
  change shift hν hW ht (Pulse.position p) (τ (Pulse.time p) Ω) = Ω
  rw [Light.Plane.time_origin hν hV ht (by simp),shift_origin]

theorem translation_time (s : ℝ) : (translation hν hW ht).op (Lower.Surface.slice s 0) = τ s := by
  rw [translation_slice,shift_zero,one_mul]

theorem translation_plane (y : ℂ) : (translation hν hW ht).op (Pulse.plane y) = shift hν hW ht y := by
  rw [← Lower.Surface.slice_zero,translation_slice,Complex.ofReal_zero,Light.Plane.time_zero,mul_one]

theorem zero_energy (x : H) (hx : ∀ s : ℝ, (translation hν hW ht).op (Lower.Surface.slice s 0) x = x)
    (y : ℂ) : (translation hν hW ht).op (Pulse.plane y) x = x := by
  rw [translation_plane]
  exact shift_fix hν hW ht x (fun s => by simpa only [translation_time] using hx s) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
