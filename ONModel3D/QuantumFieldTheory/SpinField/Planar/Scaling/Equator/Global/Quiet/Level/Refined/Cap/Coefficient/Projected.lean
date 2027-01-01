module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Sector

/-! A bound on the projected leaf is enough because every transported magnetic mode is in that sector. The orthogonal projection realizes the sector as the energy-zero eigenspace used by the homogeneous estimate. -/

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

open UniqueCFT.Geometry.Wedge (conjugate_mul conjugate_inv)
open UniqueCFT.Modular.Inclusion (Kinematics boostAt_eq)
open Thermal.Dose.Transport.Physical (disk_dilate)
variable {w C R θ σ : ℝ}
local notation "M₀" => boostAt G.vacuum (G.net.cut 0)

variable (h : Joint Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (g : Scalar.Placement G j W a k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
local notation "L₀" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))

open Thermal.Dose.Transport.Physical (unitRadial radial unit_mem)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Geometry.Wedge (Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Twist.Price (Bounded Actual)
variable {J : Conjugation H} {l : Flow (Motion H)} {p' : ℝ → H →L[ℂ] H}
    {F : H → ℝ}

open Scalar (generated generators)
local notation "K₀" => generated (generators j c)

theorem projected [(generated (generators j c)).HasOrthogonalProjection] (d : ℝ) (m : ℕ)
    (hF : Twist.Price.Projected u v K₀ U F b) :
    ∃ y, Actual u v (F ∘ U.symm) y ∧ Priced P d m b y := by
  obtain ⟨y,hy,hh⟩ := hF
  refine ⟨y,hy,fun z hz _ => ?_⟩
  have he : (K₀).starProjection (P.map z.val) = exp (-0) • P.map z.val := by
    rw [neg_zero,Real.exp_zero,one_smul,Submodule.starProjection_eq_self_iff.mpr (P.mem hz)]
  have h (w : H) (h₁ : ‖w‖ ≤ 1) (h₂ : (K₀).starProjection w = exp (-0) • w) :
      ‖⟪y,w⟫_ℂ‖ ≤ b := by
    rw [neg_zero,Real.exp_zero,one_smul] at h₂
    exact hh w (Submodule.starProjection_eq_self_iff.mp h₂) h₁
  exact (estimate he h).trans_eq (congrArg (b * ·) (norm_map P hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
