module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! The radial heat of the physical plane is compact once nonnegative lattice kernels
fade. The magnetic projection is obtained with this compactness input. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Rigid.Special
open Equator.Rigid.Special.Axis.Dilation (Space Speed core unit Reality.plane)
open Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.Pressure (heat)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net (Light.Plane.realize hν v₀ τ) N J
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW τ
local notation "Θ" => Reality.plane hν v₀ τ


/-- The split and the projection estimate on the physical disks. -/
theorem physical_pinched {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) (h : Speed G T)
    (S : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (hf : Pinch.Fades hν hW τ (Light.Plane.time hν v₀ τ Complex.I)) :
    Pinched (inversion h) (heat S₀.clock) (disk G) := by
  have heq := disc_disk hν hS ha hl hn hu hW ht he
  have hκ : heat S₀.clock 1 = Light.Plane.time hν v₀ τ Complex.I := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [heat_time hν hS ha hl hn hu hW ht he S₀ zero_le_one,Complex.ofReal_one,one_mul]
  rw [← hκ] at hf
  refine Pinch.of_small S₀ h ?_ (Light.Plane.origin_norm ..) (fun b hb A hA => ?_) (fun δ hδ => ?_)
  · intro b c hb hc
    rw [← heq,← heq]
    exact Planar.Recovery.Plane.Physical.tensor hν hS ha hl hn hu hW ht he Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hb) Metric.isOpen_ball Metric.isBounded_ball
      (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hc))
  · rw [← heq] at hA ⊢
    exact S.flip_in hb hA
  · obtain ⟨s,hs,hfix⟩ := Pinch.small hν hW τ (S.heats.contract _ zero_le_one) hf hδ
    refine ⟨s,hs,?_⟩
    rw [← heq]
    exact hfix

include r in
/-- The radial contraction of the physical space with its magnetic projection. -/
theorem physical_heated_of_fades (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T) (g : Geometric D₀ (inversion h) Θ (scaling h))
    (hf : Pinch.Fades hν hW τ (Light.Plane.time hν v₀ τ Complex.I)) :
    ∃ m, Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m ∧
      ∀ x, m x = x ↔ x ∈ Set.range J := by
  have hm := Planar.Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he
  let R := LinearMap.range (J).toLinearMap
  have hR : (R : Set (Hilbert hν v₀ τ)) = Set.range J := LinearMap.coe_range _
  have hc : IsClosed (R : Set (Hilbert hν v₀ τ)) := by
    rw [hR]
    exact (J).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace R := hc.completeSpace_coe
  have S := physical_stage r hν hS ha hl hn hu hW ht he K S₀ h
  refine ⟨R.starProjection, S.heated g hm.masa (upper_closed hν hW τ) (fun b hb => ?_)
    ((physical_pinched r hν hS ha hl hn hu hW ht he S₀ h S hf).compact S.heats unit_mem) (hm.span.trans hR.symm), fun x => ?_⟩
  · rw [heat_time hν hS ha hl hn hu hW ht he S₀ hb]
    exact Light.Plane.time_origin hν v₀ τ (by simpa using hb)
  · rw [Submodule.starProjection_eq_self_iff, ← hR]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
