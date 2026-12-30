module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Physical

/-! For magnetic vectors in the physical frame, the real part of
the time-zero magnetic observation on the same coupling represents
every lattice reading in norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Thermal.Dose.Transport.Physical Thermal.Dose.Transport.Physical.Mesh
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
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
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

variable (d : Surface r hν hS ha hl hn hu hW ht he)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) (ht.mono_left hu)))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) (ht.mono_left hu))))

local notation "F" => fiber d.heated I hI
local notation "V" => value d.heated I hI
local notation "L" => motion d.stage d.heated I hI
local notation "A" => Axis.Purity.frame hν hW τ (realizes hν hu hW ht d.heated I hI)


open Planar.Recovery.Plane.Embedding (lattice lattice_limit)
open Planar.Recovery.Plane.Transport (embed embedded)
open Planar.Recovery.Plane (face_le space)
open Axis.Purity (carry carry_ae reading_close)
open Stiffness.Markov (reindex_symm)

theorem magnetic : Magnetic r hν id A := by
  intro x hx
  obtain ⟨y,hy⟩ := (d.range _).mp ((value_magnetic d.heated I hI x).mp hx)
  have h₀ : Light.Plane.toWhole hν hW τ (V x) = Light.Ultra.vector U (lattice r y) := by
    rw [← hy]
    apply (Light.Plane.embed hν v₀).injective
    rw [Light.Plane.embed_toWhole,Planar.Recovery.Plane.Embedding.j_realize]
    rfl
  have hx' := reading_close hν τ h₀
  let Y := Complex.reCLM.compLpL 2 μ.toMeasure y.val
  let v (i) := (lattice r y).val i
  have hv (i) : embed (upright r hν i) (carry hν (v i)) =
      Complex.reCLM.compLpL 2 ρ
        (Planar.Recovery.Plane.Embedding.insert (r.mesh i) face_le (v i)) := by
    apply Lp.ext
    refine (embedded (upright r hν i) (carry_ae hν (v i))).trans ?_
    refine EventuallyEq.trans ?_ (Complex.reCLM.coeFn_compLpL _).symm
    filter_upwards [Lp.coeFn_compMeasurePreserving (v i).val (r.mesh i)] with ξ he
    change ((v i).val (Stiffness.Markov.reindex _ (Stiffness.Markov.reindex _ (π i ξ)))).re =
      Complex.reCLM (Lp.compMeasurePreserving _ (r.mesh i) (v i).val ξ)
    rw [reindex_symm,he]
    rfl
  have hy' : Complex.reCLM.compLpL 2 ρ
      (Planar.Recovery.Plane.Embedding.pull r.field y.val) = embed r.field Y := by
    apply Lp.ext
    refine (Complex.reCLM.coeFn_compLpL _).trans ?_
    exact ((Lp.coeFn_compMeasurePreserving y.val r.field).fun_comp Complex.reCLM).trans
      (embedded r.field (Complex.reCLM.coeFn_compLpL y.val)).symm
  have ht' := ((Complex.reCLM.compLpL 2 ρ).continuous.tendsto _).comp
    ((lattice_limit r hν hS ha hl hn y).mono_left hu)
  rw [hy'] at ht'
  refine ⟨Y,ht'.congr_dist ?_⟩
  refine hx'.congr fun i => ?_
  simp only [Function.comp_apply,id_eq]
  rw [← hv,LinearIsometry.dist_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
