module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Unit
import Mathlib.Tactic.Positivity

/-! The quarter leg of an exterior source is unique and is carried to the leg of the transported source by a vacuum symmetry of the unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {B : Tensor}

open Selection.Letter.Packet.Field
open Channel (output)
open Cayley (Far)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open Cap.Cross (Leg)

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {x Ω y z : H}
    {U : Motion H} {M : VonNeumannAlgebra H}
    {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {p₁ : ℝ × ℝ} {T t : ℝ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
    {s : Radial.System Q Δ}

local notation "D" => planeNet G.net (ball 0 1)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

theorem unique (hy : Leg u v x y) (hz : Leg u v x z) : y = z := by
  apply Nest.unique (r := u) (t := v)
  intro A hA
  rw [← inner_conj_symm,← inner_conj_symm (x := z),hy _ hA,hz _ hA]

theorem transport (h : Leg u v x y) (hu : U Ω = Ω) (hm : conjugate U M = M) :
    Leg u v (U x) (U y) := by
  intro A hA
  let B := U.conjStarAlgEquiv.symm A
  have hb : B ∈ M := mem_conjugate.mp (show A ∈ conjugate U M from hm.symm ▸ hA)
  have he : U.conjStarAlgEquiv B = A := U.conjStarAlgEquiv.apply_symm_apply _
  rw [← he,← Scalar.test_move u v u v hm hu hb,U.inner_map_map,h _ hb,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply,
    ← U.inner_map_map Ω (B x),hu]

structure Preserves (G : Ground H) (U : Motion H) : Prop where
  vacuum : U G.vacuum = G.vacuum
  disk : conjugate U (planeNet G.net (ball 0 1)) = planeNet G.net (ball 0 1)

theorem sample (r : Echo.Sample G j d hΔ hT x p₁ t) (P : Mode.Embedding s d j)
    (hu : Preserves G U) (ha : Far a) (hb : Far b) (he : U (j a.wave) = j b.wave) :
    U (P.map (output s false ha)) = P.map (output s false hb) := by
  have m := r.record.sample
  obtain ⟨W,k,g,hc,_⟩ := m.frame
  have hs := m.state.scale
  have hk := r.kept
  unfold Table.net at hk
  rw [Scalar.position hs,smul_zero] at hk
  have hp := Pose.polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) hk
  obtain ⟨e,_⟩ := g.normalized one_pos
  have h₁ := transport (Pose.unit g hc hp e.cyclic e.dual ha).leg hu.vacuum hu.disk
  rw [he] at h₁
  rw [P.sample a ha,P.sample b hb]
  exact unique h₁ (Pose.unit g hc hp e.cyclic e.dual hb).leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
