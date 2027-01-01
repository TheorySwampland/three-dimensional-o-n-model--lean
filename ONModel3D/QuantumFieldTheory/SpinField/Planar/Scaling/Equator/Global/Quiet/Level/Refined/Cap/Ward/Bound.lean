module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Mixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The projection inequality controls an inserted fourth-moment
variable supported in a time slab, on either side of the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project recordSpace)
open Planar.Recovery.Strong.Magnetic (info info_mono)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Selection.Letter.Packet.Field.Plane.Projection (pull pull_read)
open scoped Topology ENNReal RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ r : ℝ}


theorem above_lower {x : Fourth Q} (hx : x ∈ supported Q r) :
    AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (above (2*r))] (lower Q x) Q.toMeasure :=
  (mem_lpMeas_iff_aestronglyMeasurable.mp hx).congr (lower_ae _).symm

theorem below_reflect (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    {Z : Fourth Q} (hZ : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (above (-r))] Z Q.toMeasure) :
    AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below r)] (reflect hr Z) Q.toMeasure := by
  obtain ⟨f,hf,he⟩ := hZ
  exact ⟨f ∘ zeroMirror,hf.comp_measurable (mirror_above r),
    (reflect_ae hr Z).trans (hr.quasiMeasurePreserving.ae_eq_comp he)⟩

theorem below_product (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (h : 0 < r) {Z y : Fourth Q} (hZ : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below r)] Z Q.toMeasure)
    (hy : y ∈ supported Q r) :
    AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below r)] (multiply Q Z (reflect hr y)) Q.toMeasure := by
  have he : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (above (-r))] y Q.toMeasure :=
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy).mono (info_mono fun _ h' =>
      (show -r < 2*r by linarith only [h]).trans h')
  exact (hZ.mul (below_reflect hr he)).congr (multiply_ae _ _).symm

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hc : Stress.ConformalLaw Q Δ) (h : 0 < r)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

include hν hS hQ hn hc h

theorem joint_bound {Z x y : Fourth Q}
    (hZ : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below r)] Z Q.toMeasure)
    (hx : x ∈ supported Q r) (hy : y ∈ supported Q r) :
    ⟪lower Q Z,joint hr x y⟫^2 ≤ ‖Z‖^2 * ‖wave Q x‖ * ‖x‖ * ‖y‖^2 := by
  rw [joint_inner,wave_norm]
  refine (slab hν hS hQ hn hc h (above_lower hx) (below_product hr h hZ hy)).trans ?_
  have hy' := multiply_norm Z (reflect hr y)
  rw [LinearIsometry.norm_map] at hy'
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (lower_norm x) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hy' 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem mixed_bound {Z x y : Fourth Q}
    (hZ : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (central r)] Z Q.toMeasure)
    (hx : x ∈ supported Q r) (hy : y ∈ supported Q r) :
    ⟪lower Q Z,mixed hr x y⟫^2 ≤ ‖Z‖^2 * ‖wave Q x‖ * ‖x‖ * ‖y‖^2 := by
  have ha := joint_bound hν hS hQ hn hc h hr (Z := Z)
    (hZ.mono (info_mono Set.inter_subset_right)) hx hy
  have hb := joint_bound hν hS hQ hn hc h hr (Z := reflect hr Z)
    (below_reflect hr (hZ.mono (info_mono Set.inter_subset_left))) hx hy
  rw [lower_reflect,LinearIsometry.norm_map] at hb
  rw [mixed_inner]
  nlinarith only [ha,hb,sq_nonneg (⟪lower Q Z,joint hr x y⟫ - ⟪pull hr (lower Q Z),joint hr x y⟫)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
