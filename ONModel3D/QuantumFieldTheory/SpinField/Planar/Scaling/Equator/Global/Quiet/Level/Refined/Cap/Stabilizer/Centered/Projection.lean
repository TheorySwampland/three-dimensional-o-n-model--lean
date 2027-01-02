module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value

/-! A scalar chart preserves spin order on the full closed magnetic sector. Equality of the two projected rows forces the projected row to be even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Critical hiding halfTurn
open Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space future)
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open Cayley (Far radial transform)
open Channel (turn shape compact record output)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ c : ℝ} {a b : Test Q c} {k : Keeps Q Level.Even.Sign.antipode}
    (s : Radial.System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))
open Annulus.Symmetry (halfTurn action)
open Plane.Vertex (unit)
local notation "A" => action s ho halfTurn
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (generated generators Placement)
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {s} {ho} {d : Scalar.Law Q c Δ} {z x y : H}
    {v w : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    (P : Mode.Embedding s d j) (g : Placement G j U d k)

local notation "K₀" => generated (generators j c)
local notation "C₀" => Mode.core s c
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos
local notation "Ω₀" => Stress.Shear.Positive.vacuum (normalizedKernel Q) Δ

open Scalar (Acts)

omit [CompleteSpace H] in
theorem commute {S : Set H} {Ω : H} (h : Acts S Ω U V) (hz : z ∈ generated S) :
    U (V z) = V (U z) := by
  let L := (U*V).toContinuousLinearEquiv.toContinuousLinearMap -
    (V*U).toContinuousLinearEquiv.toContinuousLinearMap
  have he : generated S ≤ L.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    exact fun x hx => sub_eq_zero.mpr (h.sign x hx)
  exact sub_eq_zero.mp (he hz)

variable {P}

include g in
theorem projected [(generated (generators j c)).HasOrthogonalProjection]
    (e : Intertwines P ho U) (hv : Acts (generators j c) G.vacuum U V)
    (hz : z ∈ K₀) (hz₁ : z = (K₀).starProjection (V.symm y))
    (hz₂ : z = (K₀).starProjection (V.symm (U.symm y))) (hy : ⟪y,G.vacuum⟫_ℂ = 0) :
    U z = z ∧ ⟪z,G.vacuum⟫_ℂ = 0 := by
  have hK : G.vacuum ∈ K₀ :=
    Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  constructor
  · refine P.characterize g (e.keeps g hz) hz fun v h => ?_
    have he : ⟪z,U (P.map v)⟫_ℂ = ⟪y,V (U (P.map v))⟫_ℂ := by
      rw [hz₁,Quest.tested (e.keeps g (P.mem h)),← V.inner_map_map (V.symm y),V.apply_symm_apply]
    have hf : ⟪z,P.map v⟫_ℂ = ⟪U.symm y,V (P.map v)⟫_ℂ := by
      rw [hz₂,Quest.tested (P.mem h),← V.inner_map_map (V.symm _),V.apply_symm_apply]
    rw [← U.inner_map_map (U z) (P.map v),e.twice g hz,he,← commute hv (P.mem h),hf,
      ← U.inner_map_map (U.symm y),U.apply_symm_apply]
  rw [hz₁,Quest.tested hK,← V.inner_map_map (V.symm y),V.apply_symm_apply,hv.fixed,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
