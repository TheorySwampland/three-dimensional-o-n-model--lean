module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic

/-! The physical space of a realizing grid is a fiber. Its heat is the radial contraction,
its frame is given by the lattice planes, and its motions are the physical dilation,
inversion and heat. -/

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

open Equator.Rigid.Special.Axis.Dilation (Dilates dilation)
open Equator.Rigid.Special.Axis.Purity
open Thermal.Exclusion.Delete.Exterior.Motion (Plates)
open Thermal.Exclusion.Detection.Mixing (PositivePlane)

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


include r in
/-- The radial contraction of the physical space with its magnetic projection. -/
theorem physical_heated (K : UniqueCFT.Modular.Inclusion.Kinematics G) {V : ℝ → Motion (Hilbert hν v₀ τ)}
    (S₀ : Space G T V) (h : Speed G T) (g : Geometric D₀ (inversion h) Θ (scaling h)) (hN : Nested S₀) :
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
    (radial_compact h S₀ hN unit_mem) (hm.span.trans hR.symm), fun x => ?_⟩
  · rw [heat_time hν hS ha hl hn hu hW ht he S₀ hb]
    exact Light.Plane.time_origin hν v₀ τ (by simpa using hb)
  · rw [Submodule.starProjection_eq_self_iff, ← hR]
    rfl

section Frame

theorem realizes {D : VonNeumannAlgebra (Hilbert hν v₀ τ)} {K m : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ}
    (h : Heated N D (upper hν hW τ) Θ K m) (I : Submodule ℂ (Hilbert hν v₀ τ))
    (hI : IsClosed (I : Set (Hilbert hν v₀ τ))) :
    Realizes Θ (fiber h I hI) (value h I hI) where
  add := value_add h I hI
  smul := value_smul h I hI
  norm := value_norm h I hI
  fixed := value_real h I hI
  onto _ hy := value_onto h I hI hy

include hu in
theorem frame_positive {D : VonNeumannAlgebra (Hilbert hν v₀ τ)} {K m : Hilbert hν v₀ τ →L[ℂ] Hilbert hν v₀ τ}
    (h : Heated N D (upper hν hW τ) Θ K m) (I : Submodule ℂ (Hilbert hν v₀ τ))
    (hI : IsClosed (I : Set (Hilbert hν v₀ τ))) :
    PositivePlane (frame hν hW τ (realizes hν hu hW ht h I hI)) := by
  refine Axis.Purity.frame_positive hν hW τ _ fun z hz => ?_
  obtain ⟨ξ, hξ, h₁⟩ := cone_section hu ((value_positive h I hI z).mp hz)
  exact ⟨ξ, h₁.symm, hξ⟩

end Frame

/-- The heat, the dilations and the frame agree with the lattice planes. -/
theorem physical_plates {V : ℝ → Motion (Hilbert hν v₀ τ)} (S₀ : Space G T V) (h : Speed G T)
    (hd : Dilates G T (dilation h.future)) {m}
    (S : Stage N D₀ (upper hν hW τ) Ω (inversion h) Θ (scaling h) (heat S₀.clock))
    (q : Heated N D₀ (upper hν hW τ) Θ (unitRadial (inversion h) (scaling h) (heat S₀.clock)) m)
    (I : Submodule ℂ (Hilbert hν v₀ τ)) (hI : IsClosed (I : Set (Hilbert hν v₀ τ)))
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1)) :
    Plates (frame hν hW τ (realizes hν hu hW ht q I hI)) (motion S q I hI) M := by
  refine Axis.Purity.Plate.frame_plates_of_unit hν hW τ _ hM
    (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he) hd (unit_step S q I hI)
    (fun x => ?_) (fun s _ x => value_spread S q I hI s x)
  rw [← heat_time hν hS ha hl hn hu hW ht he S₀ zero_le_one]
  exact value_tick S q I hI x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
