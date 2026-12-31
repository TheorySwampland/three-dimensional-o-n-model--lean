module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Keep

/-! Rescale a cone-preserving local contraction to the unit disk.
Its action and adjoint on the original disk are represented there
by a single pair of real fiber labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Filter Set
open scoped Pointwise Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set ℂ → VonNeumannAlgebra H} {M D : VonNeumannAlgebra H} {P : Set H}
    {C : Conjugation H} {T m A : H →L[ℂ] H} {K ε : ℝ}

open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open Real (exp log)

variable {J : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {Ω : H} {a : ℝ}
    (S : Stage N D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated N D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "L" => motion S h I hI
local notation "V" => value h I hI
local notation "Z" => labels h I hI (N (disc 1))

include g in
theorem label (ha : 0 < a) (hA : A ∈ contractions (N (disc a)) P) :
    ∃ B ∈ Z, B.adjoint ∈ Z ∧ ∀ x : (F).E,
      V ((L).L a (B x)) = A (V ((L).L a x)) ∧
      V ((L).L a (B.adjoint x)) = star A (V ((L).L a x)) := by
  let W := l (log a)
  let Y := W.conjStarAlgEquiv.symm A
  have hy : Y ∈ N (disc 1) := by
    apply (mem_conjugate (u := W) (A := A)).mp
    unfold W
    rw [S.dilate _ _ one_pos,mul_one,Real.exp_log ha]
    exact hA.1
  have hn : ‖Y‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖W.symm (A (W x))‖ ≤ _
    rw [W.symm.norm_map]
    exact (A.le_of_opNorm_le hA.2.1 _).trans_eq (by rw [W.norm_map])
  have hp (x) (hx : x ∈ P) : Y x ∈ P := by
    change (l (log a)).symm (A (l (log a) x)) ∈ P
    rw [flow_symm]
    exact S.scale_keeps g _ (hA.2.2 _ (S.scale_keeps g _ hx))
  obtain ⟨_,_,⟨board⟩⟩ := h.board
  have hs := adjoint_keeps board hp
  let B := lift h I hI Y (h.real_keeps hp)
  have he (x) : V (B x) = Y (V x) := value_lift h I hI Y _ x
  have he' (x) : V (B.adjoint x) = star Y (V x) := value_adjoint h I hI he x
  refine ⟨B,⟨Y,hy,hn,hp,rfl⟩,⟨star Y,star_mem hy,by rw [norm_star]; exact hn,hs,?_⟩,?_⟩
  · refine ContinuousLinearMap.ext fun x => value_injective h I hI ?_
    rw [he',value_lift]
  intro x
  have hw (z) : V ((L).L a z) = W (V z) := value_spread S h I hI a z
  rw [hw,hw,hw]
  rw [he,he',show star Y = W.conjStarAlgEquiv.symm (star A) from (map_star _ _).symm]
  exact ⟨W.apply_symm_apply _,W.apply_symm_apply _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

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
namespace Surface

variable (d : Surface r hν hS ha hl hn hu hW ht he)

include d in
theorem generates_at (a : ℝ) : Bright.Generates (N (disc a)) (upper hν hW τ) := by
  obtain ⟨_,_,⟨B⟩⟩ := d.heated.board
  exact Bright.positive_generates r hν hS ha hl hn hu hW ht he B Metric.isOpen_ball Metric.isBounded_ball

end Surface
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
