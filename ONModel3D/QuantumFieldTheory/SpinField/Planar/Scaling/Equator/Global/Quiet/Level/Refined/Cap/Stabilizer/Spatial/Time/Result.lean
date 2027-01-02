module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Result
import Mathlib.Tactic.Positivity

/-! Every enclosing physical disk gives an even observed magnetic row. Time reflection and the transverse half turn together implement central parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Set Metric Filter MeasureTheory Critical Critical.Interaction
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Ratio (radius)
open Fast (vector)
open Scalar (Test)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c Δ t T b₀ δ i o : ℝ} {p₁ : ℝ × ℝ} {p₀ : ℂ}
    {d : Scalar.Law Q c Δ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

local notation "W" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => radius p₁

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x p₁ t)

open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Stress.Insertion.Radial (spatial)
open Scalar (generated generators)
open Stress.WardFlux.Chart (axis_reflection)
open Stress.Geometry (reflection_symm)
open Matrix

local notation "F₀" => Window.innerForm W G.vacuum κ (Dyadic.step t) p₀ b₀ i o
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "B₀" => Stress.reflection (QFTInfra.CFT.axis 0)

variable {s : Radial.System Q Δ} {ρ : ℝ} {hρ : 0 < ρ}
    {l : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    (hP : Pair (Table.net G p₁) (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀))
    (hR : Time.Real G j d) (hU : Ward.Spin.Rotations (Mode.core s c)) (hρ' : Level.orbit p₁ * b₀ < ρ)
    (hu : Mode.Reads s d (Echo.amplitude j G.vacuum
      (Window.innerForm (Table.net G p₁) G.vacuum (radius p₁) (Dyadic.step t) p₀ b₀ i o))
      (Level.orbit p₁ • p₀) hρ l)

include hν hS hp hQ hn r hP ha hR hU hρ' hu

theorem reflected_row : spatial G₀ Δ B₀ l = l := by
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_⟩ := m.frame
  have hs := m.state.scale
  have he := r.kept
  unfold Table.net at he
  rw [Scalar.position hs,smul_zero] at he
  have hk := Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) he
  have hz : IsClosed (generated (generators j c) : Set H) := isClosed_closure
  let : CompleteSpace (generated (generators j c)) := hz.completeSpace_coe
  have ht := (r.disk hν hS hp hQ hn hP ha).1.inside _ ((lt_div_iff₀' hs).mpr hρ')
  unfold Table.net at ht
  rw [Scalar.position hs,mul_div_cancel₀ _ hs.ne'] at ht
  exact fixed hν hS hp hQ hR hU g hc hk ht hu

theorem central : spatial G₀ Δ (-1) l = l := by
  have hB : (-B₀)ᵀ * (-B₀) = 1 := by rw [transpose_neg,neg_mul_neg,orthogonal]
  have he : (-B₀) *ᵥ QFTInfra.CFT.axis 0 = QFTInfra.CFT.axis 0 := by
    rw [neg_mulVec,axis_reflection]
    simp [QFTInfra.CFT.axis,two_smul]
  have ht : (-B₀)*B₀ = -1 := by
    have h := orthogonal
    rw [reflection_symm] at h
    rw [neg_mul,h]
  rw [← ht,Transverse.compose s hB orthogonal,
    reflected_row hν hS hp hQ hn r hP ha hR hU hρ' hu]
  exact observed hν hS hp hQ hn r hP ha hu _ hB he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
