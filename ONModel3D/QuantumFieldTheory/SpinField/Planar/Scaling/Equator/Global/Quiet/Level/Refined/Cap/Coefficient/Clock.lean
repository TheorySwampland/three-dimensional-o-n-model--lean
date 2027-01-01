module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Whole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! For a main disk the same return chart factors after removing the exterior collar. The remaining modular rapidity is kept explicitly. -/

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

open Twist.Sheet (breadth size breadth_nonneg size_pos normalize_vacuum)
open Twist.Fan (width angle)
variable {u₀ : ℝ} {k₀ n i : ℕ}
    (f : Space G T V) (b₀ : Speed G T) (K : Kinematics G)
local notation "r₀" => Twist.Sheet.size (breadth k₀)*Twist.Fan.width k₀ n
local notation "W₀" => Twist.Sheet.normalize b₀ V σ u₀ k₀ n i
local notation "S₀" => (Boost.lorentz G V σ (Twist.Fan.width k₀ n) (Twist.Fan.angle k₀ n i))⁻¹ *
    scaling b₀ (log ((Twist.Sheet.size (breadth k₀)*Twist.Fan.width k₀ n)/C))

open Thermal.Dose.Transport.Physical (cones clock develop_disc inversion heats)
open UniqueCFT.Entropy.Pulse (planeNet_open)
open UniqueCFT.Geometry.Wedge (conjugate_mono)
open UniqueCFT.Entropy.Pressure (heat)
open Real (sqrt arsinh)
local notation "p₀" => Twist.Fan.radius u₀ R
local notation "E₀" => common b₀ σ u₀ C * scaling b₀ (log (Twist.Fan.radius u₀ R / r))
local notation "T₀" => σ*sqrt (u₀^2+R^2)/C
local notation "τ₀" => -(σ*arsinh (R/u₀))
local notation "X₀" => clock T (σ*sqrt (u₀^2+R^2)/C) * scaling b₀ (log (R/C))
local notation "U₀" => unitary (standard u v)


theorem disk_eq (G : Ground H) (r : ℝ) :
    planeNet G.net (ball 0 r) = disk G r := by
  rw [planeNet_open _ isOpen_ball,disk,← develop_disc]
  rfl

theorem same_group {D : VonNeumannAlgebra H}
    (hu : Cyclic B Ω) (hv : Cyclic B.commutant Ω) (hi : Cyclic D Ω)
    (hj : Cyclic D.commutant Ω) (he : B = D) :
    unitary (standard hu hv) = unitary (standard hi hj) := by
  subst D
  rfl

include f in
theorem principal (hs : |σ| = 1) (hu : 0 < u₀) (hR : 0 < R) (hC : 0 < C) (hr : 0 < r) :
    E₀ * scaling b₀ (log r) = X₀ * U₀ τ₀ := by
  have hp := (Twist.Fan.radius_mem hu hR).1
  have hx := Boost.whole f b₀ hs hu hR
  rw [← same_group u v _ _ (Timelike.disk_one G)] at hx
  rw [mul_assoc,← (scaling b₀).add,← Real.log_mul (div_pos hp hr).ne' hr.ne',
    div_mul_cancel₀ _ hr.ne',common,mul_assoc,hx,← mul_assoc,← mul_assoc,
    (cones b₀ f).scale,Real.exp_log (one_div_pos.mpr hC),
    mul_assoc (clock T _),← (scaling b₀).add,
    ← Real.log_mul (one_div_pos.mpr hC).ne' hR.ne',
    show 1/C*R=R/C by ring,show 1/C*(σ*sqrt (u₀^2+R^2)) = T₀ by ring]
  simp only [mul_assoc,neg_mul]

include f in
theorem principal_fixed : E₀ G.vacuum = G.vacuum :=
  (congrArg (common b₀ σ u₀ C) (scale_fixed b₀ _)).trans (common_fixed f b₀ _ _ _)

include K f in
theorem principal_room (hs : |σ| = 1) (hu : 0 < u₀) (hR : 0 < R)
    (hC : 64 ≤ C) (hr : 0 < r) (hi : p₀/r ≤ 1-u₀/16)
    (hc : Corner.Circles G) (hm : Seamless (planeNet G.net)) :
    conjugate E₀ D₁ ≤ D₁ := by
  rw [conjugate_mul,disk_eq G 1,disk_dilate b₀ f,mul_one,
    Real.exp_log (div_pos (Twist.Fan.radius_mem hu hR).1 hr),← disk_eq,← disk_eq]
  exact (conjugate_mono _ (hm.planar.isotone (ball_subset_ball hi))).trans
    (support f b₀ K hs hu hC hc hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
