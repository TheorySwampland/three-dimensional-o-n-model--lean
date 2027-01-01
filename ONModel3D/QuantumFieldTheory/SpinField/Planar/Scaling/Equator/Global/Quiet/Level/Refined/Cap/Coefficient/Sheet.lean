module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Lorentz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Normalize
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All leaves and all conditional-information terms are transported to one fixed chart. In that chart the coefficient satisfies the bound used by the logarithmic window tree. -/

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


def common (b₀ : Speed G T) (σ u₀ C : ℝ) : Motion H :=
  scaling b₀ (log (1/C)) * Boost.chart b₀ σ u₀

include f in
theorem factor (hC : 0 < C) (hR : 0 < r₀) :
    S₀ * W₀ = common b₀ σ u₀ C := by
  rw [← Boost.normalized f b₀ hC hR,Twist.Sheet.normalize,Boost.motion,common]
  group

include f in
theorem frame_fixed : S₀ G.vacuum = G.vacuum := by
  let γ := Boost.lorentz G V σ (Twist.Fan.width k₀ n) (Twist.Fan.angle k₀ n i)
  change γ.symm (scaling b₀ (log ((Twist.Sheet.size (breadth k₀)*Twist.Fan.width k₀ n)/C)) G.vacuum) = _
  rw [scale_fixed]
  exact γ.symm_apply_eq.mpr (Boost.lorentz_vacuum f _ _ _).symm

include f K h hν hS hp hQ g hg hk in
theorem local_row (hw' : Rotations C₀)
    (hV : ∀ θ : ℝ, ∀ z ∈ C₀, V θ (P.map z) =
      P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ z))
    (hs : |σ| = 1) (hw : Twist.Fan.width k₀ n ∈ Ioc (0:ℝ) 1)
    (hc : 16*Twist.Sheet.size (breadth k₀) ≤ C)
    (hp' : ∀ (r : ℝ) (hr : 0 < r) (b : Scalar.Test Q c),
      scaling b₀ (log r) (j (Pose.near a 0 hr b).wave) = j b.wave)
    (hb : 0 ≤ b) (m : ℕ)
    (hF : ∃ y, Actual u v (F ∘ (W₀).symm) y ∧ Priced P d m b y) :
    ∃ y : H, Actual u v (F ∘ (common b₀ σ u₀ C).symm) y ∧
      ∀ z : V₀, z.val ∈ C₀ → ‖z‖ ≤ 1 →
        (A₀).C z = ((m:ℝ)*(m+1)) • z →
        ‖⟪C^d • P.map z.val,y⟫_ℂ‖ ≤
          Twist.Log.payment (breadth k₀) σ d m (Twist.Fan.width k₀ n) b := by
  obtain ⟨y,hy,he⟩ := hF
  have hR := mul_pos (size_pos (breadth_nonneg k₀)) hw.1
  have hc' : 16*r₀ ≤ Twist.Fan.width k₀ n*C := by
    rw [← mul_assoc,mul_comm (16 * _)]
    exact mul_le_mul_of_nonneg_left hc hw.1.le
  have hC := (ratio hw.1 hw.2 hR hc').1
  have hd := room f b₀ K hs hw.1 hw.2 hR hc' (Twist.Fan.angle k₀ n i)
  have hv : S₀ G.vacuum = G.vacuum := frame_fixed f b₀
  have hh := he.lorentz h hν hS hp hQ g hg hk u v f b₀ K hw' hV
    hs hw.1 hw.2 hR hc' (Twist.Fan.angle k₀ n i) (hp' _ _) hy.in_range hb hv hd
  refine ⟨_,Carry.align u v hv hd (factor f b₀ hC hR) hy,fun z hz hz' hspin => ?_⟩
  exact entry P hC hR hb hh hz hz' hspin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
