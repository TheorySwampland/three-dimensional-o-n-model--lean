module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Horizontal

/-! Bounds on primary coefficients propagate under a physical contraction and an orthogonal change of the primary frame. It suffices to check the identities on bounded self-adjoint rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter MeasureTheory Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground boostAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Stress.Insertion.Radial (flow Eigen Lowest Primary primary_mem angles planeFrame plane_orthogonal)
open NonGaussian (betaChi)
open Real (exp log)
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : FieldLaw 2} {c Δ d r b t : ℝ} {m : ℕ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ}
    {a : Scalar.Law Q c Δ} (P : Mode.Embedding s a j)
    {x y : H}
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded d
local notation "C₀" => Mode.core s c
local notation "V₀" => Primary G₀ Δ d

open Ward.Spin (Rotations frame frame_eigen frame_val)
open Stress.Insertion.Radial (spatial turn spatial_inner)
open UniqueCFT.Geometry.Wedge (Translation)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_standard)
variable [CompleteSpace H] {G : Ground H} {U W : Motion H}
    {T : Translation H} {V : ℝ → Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {B : VonNeumannAlgebra H} {Ω : H}
local notation "D₁" => planeNet G.net (ball 0 1)


theorem propagate (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hv : U Ω = Ω)
    (hi : conjugate U B ≤ B) (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    (L : H → ℂ) (hL : Continuous L)
    (he : ∀ X : Row.self B, ⟪x,Row.quarter u v (Carry.send hi X)⟫_ℂ = L (Row.quarter u v X)) :
    ⟪x,Carry.push u v u v hv hi y⟫_ℂ = L y := by
  have hc : IsClosed {z : H | ⟪x,Carry.push u v u v hv hi z⟫_ℂ = L z} :=
    isClosed_eq (continuous_const.inner (Carry.push u v u v hv hi).continuous) hL
  refine closure_minimal ?_ hc hy
  rintro _ ⟨X,rfl⟩
  change ⟪x,Carry.push u v u v hv hi (Row.quarter u v X)⟫_ℂ = _
  rw [Carry.apply_push,he]

theorem dilate (h : Joint Q) (g : Scalar.Placement G j W a k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic D₁ G.vacuum) (v : Cyclic (D₁).commutant G.vacuum)
    (hv : U G.vacuum = G.vacuum) (hi : conjugate U D₁ ≤ D₁)
    (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hu : ∀ b : Scalar.Test Q c, U (j (Pose.near a 0 hr.1 b).wave) = j b.wave)
    {z : V₀} (hz : z.val ∈ C₀) :
    ⟪P.map z.val,Carry.push u v u v hv hi y⟫_ℂ = r^d • ⟪P.map z.val,y⟫_ℂ := by
  have hw : (⟨r,hr.1⟩:Spacing).val + ‖(0:ℂ)‖ ≤ 1 := by simpa using hr.2
  refine propagate u v hv hi hy (fun x => r^d • ⟪P.map z.val,x⟫_ℂ)
    (by fun_prop) fun X => ?_
  exact P.horizontal h g hg hk u v hw X (Carry.send hi X) hu
    (Carry.send_val hv hi X).symm hz z.property.2 z.property.1

theorem orthogonal {M : Stress.Tensor} (hM : M.transpose * M = 1)
    (z : V₀) : ‖frame s hM z‖ = ‖z‖ := by
  have he := spatial_inner s.geometry.conformal hM z.val z.val
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem rotated (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : U⁻¹ Ω = Ω) (hi : conjugate U⁻¹ B ≤ B) (ho : conjugate U B = B)
    (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    {M : Stress.Tensor} (hM : M.transpose * M = 1)
    (hu : ∀ z ∈ C₀, U (P.map z) = P.map (spatial G₀ Δ M z))
    {z : V₀} (hz : z.val ∈ C₀) :
    ⟪P.map z.val,Carry.push u v u v hv hi y⟫_ℂ =
      ⟪P.map (frame s hM z).val,y⟫_ℂ := by
  have h₀ : conjugate U⁻¹ B = B := by
    exact (congrArg (conjugate U⁻¹) ho.symm).trans (UniqueCFT.Geometry.Wedge.conjugate_inv U B)
  refine propagate u v hv hi hy (fun x => ⟪P.map (frame s hM z).val,x⟫_ℂ)
    (continuous_const.inner continuous_id) fun X => ?_
  have he : Carry.send hi X = Carry.move h₀ X := Subtype.ext rfl
  rw [he,← Carry.move_quarter u v u v h₀ hv,← U.inner_map_map (P.map z.val),
    hu _ hz,← frame_val]
  change ⟪_,U (U.symm _)⟫_ℂ = _
  rw [U.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
