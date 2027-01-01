module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The inverse hyperboloid chart sends the common exterior test algebra into a fixed enclosing disk. The numerical bound is uniform in the height. -/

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

open Twist.Sheet (boost boost_time boost_real boost_imag plus minus axial cross cone)

theorem upright (hs : |σ| = 1) (q : ℝ × ℂ) : boost σ 1 (Twist.Fan.point 0) q = q := by
  have hσ : σ^2 = 1 := (sq_abs σ).symm.trans (by rw [hs,one_pow])
  have hp : Twist.Fan.point 0 = 1 := by simp [Twist.Fan.point]
  apply Prod.ext
  · rw [boost_time,Twist.Sheet.plus,Twist.Sheet.minus]
    linear_combination q.1 * hσ
  apply Complex.ext
  · rw [boost_real,hp,Twist.Sheet.plus,Twist.Sheet.minus,axial]
    simp only [map_one,one_mul,div_one]
    ring
  rw [boost_imag,hp,Twist.Sheet.cross,map_one,one_mul]

theorem included (hs : |σ| = 1) (hu : 0 < u₀) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) (1-u₀/16)) (hC : 64 ≤ C) :
    ‖z‖ < 1 ∧ boost σ 1 (Twist.Fan.point 0) (Twist.Sheet.inverse σ u₀ z) ∈ cone C := by
  have hz' := mem_ball_zero_iff.mp hz
  have hz₁ : ‖z‖ < 1 := by linarith only [hu,hz']
  have ht : ‖z‖^2 ≤ ‖z‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) hz₁.le
  have hd : u₀/16 < 1-‖z‖^2 := by linarith only [ht,hz']
  have hd' := (div_pos hu (by norm_num : (0:ℝ)<16)).trans hd
  refine ⟨hz₁,?_⟩
  rw [upright hs]
  change |σ * (u₀*(1+‖z‖^2)/(1-‖z‖^2))| + ‖(2*u₀/(1-‖z‖^2)) • z‖ < C
  rw [abs_mul,hs,one_mul,abs_of_pos (by positivity),norm_smul,
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,← add_div]
  apply lt_of_lt_of_le _ hC
  rw [div_lt_iff₀ hd']
  linarith only [hd,mul_lt_mul_of_pos_left hz₁ hu,mul_le_mul_of_nonneg_left ht hu.le]

include K f in
theorem support (hs : |σ| = 1) (hu : 0 < u₀) (hC : 64 ≤ C)
    (hc : Corner.Circles G) (hm : Seamless (planeNet G.net)) :
    conjugate (common b₀ σ u₀ C) (planeNet G.net (ball 0 (1-u₀/16))) ≤ D₁ := by
  have hz : 0 < C := by linarith only [hC]
  have h₁ := Boost.support K f b₀ hc hm hs hu one_pos 0 isOpen_ball
    (fun z hz => included hs hu hz hC)
  rw [Boost.motion,Boost.lorentz,Real.log_one,mul_zero,base,mul_one,
    conjugate_mul,conjugate_mul] at h₁
  have h₂ := UniqueCFT.Geometry.Wedge.conjugate_le.mp h₁
  rw [Boost.reverse_disk f] at h₂
  have h₃ := UniqueCFT.Geometry.Wedge.conjugate_le.mp h₂
  rw [Boost.reverse_disk f] at h₃
  rw [common,conjugate_mul,Timelike.disk_one]
  refine (UniqueCFT.Geometry.Wedge.conjugate_mono _ h₃).trans_eq ?_
  rw [disk_dilate b₀ f,Real.exp_log (one_div_pos.mpr hz),one_div,inv_mul_cancel₀ hz.ne']

include f in
theorem common_fixed (σ u₀ C : ℝ) :
    common b₀ σ u₀ C G.vacuum = G.vacuum := by
  change scaling b₀ (log (1/C)) (Boost.chart b₀ σ u₀ G.vacuum) = _
  rw [Boost.chart_vacuum f b₀,scale_fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
