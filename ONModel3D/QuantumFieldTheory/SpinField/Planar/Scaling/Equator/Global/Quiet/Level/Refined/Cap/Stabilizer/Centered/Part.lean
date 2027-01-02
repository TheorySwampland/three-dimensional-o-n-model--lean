module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Part

/-! The magnetic real and imaginary parts inherit both constraints from their physical rows. -/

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

variable {P} {Ω : H}

theorem real_part (e : Intertwines P ho U) (hV : P.map Ω₀ = Ω)
    (hz : U z = z) (hz₀ : ⟪z,Ω⟫_ℂ = 0) :
    Ward.Compare.Centered s ho (Observer.realPart P z) := by
  refine ⟨?_,?_⟩
  · let w := Observer.realPart P z
    have hw : w ∈ C₀ := Observer.realPart_mem P z
    have he : ⟪w,A w⟫_ℝ = ⟪w,w⟫_ℝ := by
      change ⟪Observer.realPart P z,A w⟫_ℝ = ⟪Observer.realPart P z,w⟫_ℝ
      rw [Observer.realPart_pair P _ (e.stable w hw),Observer.realPart_pair P _ hw,
        ← e.equivariant w hw,← U.inner_map_map z (P.map w),hz]
    have he' : ⟪A w,w⟫_ℝ = ⟪w,w⟫_ℝ := (real_inner_comm _ _).trans he
    change A w = w
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,(A).inner_map_map,he,he']
    simp only [sub_self]
  rw [Observer.realPart_pair P _ (vacuum_mem s c),hV,hz₀,Complex.zero_re]

theorem parts (e : Intertwines P ho U) (hV : P.map Ω₀ = Ω)
    (hx : U x = x ∧ ⟪x,Ω⟫_ℂ = 0) (hy : U y = y ∧ ⟪y,Ω⟫_ℂ = 0) :
    Ward.Compare.Centered s ho (Observer.realPart P ((1/2:ℝ) • (x+y))) ∧
      Ward.Compare.Centered s ho (Observer.imagPart P ((1/2:ℝ) • (x-y))) := by
  refine ⟨real_part e hV ?_ ?_,real_part e hV ?_ ?_⟩
  · rw [← Complex.coe_smul,map_smul,map_add,hx.1,hy.1]
  · rw [← Complex.coe_smul,inner_smul_left,inner_add_left,hx.2,hy.2,add_zero,mul_zero]
  · rw [← Complex.coe_smul,map_smul,map_smul,map_sub,hx.1,hy.1]
  rw [← Complex.coe_smul,inner_smul_left,inner_smul_left,inner_sub_left,hx.2,hy.2,
    sub_zero,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
