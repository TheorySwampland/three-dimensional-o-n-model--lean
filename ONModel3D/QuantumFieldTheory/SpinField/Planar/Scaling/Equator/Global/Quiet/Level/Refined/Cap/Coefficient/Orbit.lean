module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of evaluating a rotated or contracted primary row depends only on the energy. A boost adds at most the exponential of spin times rapidity, with two real components. -/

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


def Priced (d : ℝ) (m : ℕ) (b : ℝ) (y : H) : Prop :=
  ∀ z : Primary G₀ Δ d, z.val ∈ C₀ →
    (angles s.geometry.conformal s.geometry.bounded d).C z = ((m:ℝ)*(m+1)) • z →
    ‖⟪P.map z.val,y⟫_ℂ‖ ≤ b * ‖z‖

variable {P}

omit [CompleteSpace H] in
theorem Costs.priced (h : Costs P d b y) (m : ℕ) : Priced P d m b y :=
  fun z hz _ => h z hz

theorem Priced.rotate (h : Priced P d m b y) (hw : Rotations C₀)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : U⁻¹ Ω = Ω) (hi : conjugate U⁻¹ B ≤ B) (ho : conjugate U B = B)
    (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    {M : Stress.Tensor} (hM : M.transpose * M = 1)
    (hu : ∀ z ∈ C₀, U (P.map z) = P.map (spatial G₀ Δ M z)) :
    Priced P d m b (Carry.push u v u v hv hi y) := by
  intro z hz he
  rw [rotated P u v hv hi ho hy hM hu hz]
  exact (h (frame s hM z) (hw _ hM _ hz) (frame_eigen s hM he)).trans_eq
    (congrArg (b * ·) (orthogonal hM z))

theorem Priced.dilate (h : Priced P d m b y) (hj : Joint Q)
    (g : Scalar.Placement G j W a k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic D₁ G.vacuum) (v : Cyclic (D₁).commutant G.vacuum)
    (hv : U G.vacuum = G.vacuum) (hi : conjugate U D₁ ≤ D₁)
    (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hu : ∀ b : Scalar.Test Q c, U (j (Pose.near a 0 hr.1 b).wave) = j b.wave) :
    Priced P d m (b * r^d) (Carry.push u v u v hv hi y) := by
  intro z hz he
  rw [Coefficient.dilate P hj g hg hk u v hv hi hy hr hu hz,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),mul_comm b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz he) (Real.rpow_nonneg hr.1.le _)

omit [CompleteSpace H] in
theorem Priced.combine (h : Priced P d m b y) (hb : 0 ≤ b) (hw : Rotations C₀)
    (he : ∀ z : V₀, z.val ∈ C₀ → ∀ F R : ℝ → V₀, F 0 = z → R 0 = 0 →
      (∀ u, HasDerivAt F (-(A₀).Y (R u)) u ∧ HasDerivAt R ((A₀).Y (F u)) u) →
      ⟪P.map z.val,x⟫_ℂ =
        ⟪P.map (F t).val,y⟫_ℂ + Complex.I * ⟪P.map (R t).val,y⟫_ℂ) :
    Priced P d m (2 * b * exp (m * |t|)) x := by
  intro z hz hC
  obtain ⟨F,R,hF,hR,hv⟩ := Ward.Spin.insideY s hw hz hC
  obtain ⟨_,_,hf,hr,h₁,h₂,h₃,h₄⟩ := hv t
  rw [he z hz F R hF hR (fun u => ⟨(hv u).1,(hv u).2.1⟩)]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add
    ((h _ h₃ h₁).trans (mul_le_mul_of_nonneg_left hf hb))
    ((h _ h₄ h₂).trans (mul_le_mul_of_nonneg_left hr hb))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
