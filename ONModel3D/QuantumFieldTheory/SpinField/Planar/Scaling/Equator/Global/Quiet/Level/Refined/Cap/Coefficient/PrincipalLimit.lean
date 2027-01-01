module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Convergence is needed only after magnetic projection. The two main full-sector quarter rows themselves can remain unbounded. -/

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

open Thermal.Dose.Transport.Physical (cones clock inversion heats)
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

local notation "J₀" => inversion b₀
local notation "P₀" => heat f.clock
local notation "A₁" => radial (inversion b₀) (scaling b₀) (heat f.clock)
open Scalar (generated generators)
local notation "K₁" => generated (generators j c)

omit [CompleteSpace H] in
theorem project_limit {ι : Type*} {l : Filter ι}
    {z : H} {D : Submodule ℂ H} [D.HasOrthogonalProjection]
    {y : ι → H} (hy : Tendsto (D.starProjection ∘ y) l (𝓝 x)) (hz : z ∈ D) :
    Tendsto (fun i => ⟪z,y i⟫_ℂ) l (𝓝 ⟪z,x⟫_ℂ) := by
  refine (tendsto_const_nhds.inner (𝕜 := ℂ) hy).congr fun i => ?_
  rw [Function.comp_apply,← inner_conj_symm,Quest.tested hz,inner_conj_symm]

include K f h hν hS hp hQ g hg hk in
theorem principal_limit [(generated (generators j c)).HasOrthogonalProjection]
    (q : Reading D₁ G.vacuum J₀ (scaling b₀) P₀)
    (hpos : Timelike.Positioned b₀ a j)
    (hs : |σ| = 1) (hu : u₀ ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc (0:ℝ) 2)
    (hC : 512 ≤ C) (hr : r ∈ Ioc (0:ℝ) 1) (hi : p₀/r ≤ 1-u₀/16)
    (hc : Corner.Circles G) (hm : Seamless (planeNet G.net))
    {z : V₀} (hz : z.val ∈ C₀)
    (hx : U₀ (-τ₀) (P.map z.val) ∈ range (A₁ r))
    (hx' : Cone.inverse J₀ (scaling b₀) P₀ r (U₀ (-τ₀) (P.map z.val)) ∈ K₁)
    {ι : Type*} {L : Filter ι} {f₀ : ι → H → ℝ} {Y : ι → H}
    (hY : ∀ᶠ i in L, Actual u v (f₀ i ∘ scaling b₀ (log (p₀/r))) (Y i))
    (ht : Tendsto ((K₁).starProjection ∘ Y) L (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∃ y, Actual u v (f₀ i ∘ (common b₀ σ u₀ C).symm) y ∧
      ‖⟪C^d • P.map z.val,y⟫_ℂ - R^d •
        ⟪Cone.inverse J₀ (scaling b₀) P₀ r (U₀ (-τ₀) (P.map z.val)),x⟫_ℂ‖ ≤ ε := by
  have hh := principal_room f b₀ K hs hu.1 hR.1 (by linarith only [hC]) hr.1 hi hc hm
  have hv : E₀ G.vacuum = G.vacuum := principal_fixed f b₀
  have he : E₀ * (scaling b₀ (log (p₀/r)))⁻¹ = common b₀ σ u₀ C := mul_inv_cancel_right ..
  have h₁ := tendsto_const_nhds (x := R^d) |>.smul (project_limit ht hx')
  filter_upwards [hY,(Metric.tendsto_nhds.mp h₁ ε hε)] with i hw h'
  refine ⟨_,Carry.align u v hv hh he hw,?_⟩
  rw [principal_read P h hν hS hp hQ g hg hk u v f b₀ K q hpos hs hu hR hC hr hv hh hz hx]
  rw [dist_eq_norm] at h'
  exact h'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
