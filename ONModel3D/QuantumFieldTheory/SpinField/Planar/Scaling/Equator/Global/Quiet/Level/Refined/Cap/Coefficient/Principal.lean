module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the two principal disks, time translation drops out on every primary. The remaining coefficient is the inverse radial image of the magnetic vector under the unabridged modular motion. -/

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

theorem time_small (hs : |σ| = 1) (hu : u₀ ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc (0:ℝ) 2)
    (hC : 512 ≤ C) : R/C + |T₀| ≤ 1/64 := by
  have h₀ : 0 < C := by linarith only [hC]
  have hl : sqrt (u₀^2+R^2) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by
      linarith only [pow_le_pow_left₀ hu.1.le hu.2 2,pow_le_pow_left₀ hR.1.le hR.2 2]⟩
  rw [abs_div,abs_of_pos h₀,abs_mul,hs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    ← add_div,div_le_iff₀ h₀]
  linarith only [hl,hR.2,hC]

include K f h hν hS hp hQ g hg hk in
theorem principal_read (q : Reading D₁ G.vacuum J₀ (scaling b₀) P₀)
    (hpos : Timelike.Positioned b₀ a j)
    (hs : |σ| = 1) (hu : u₀ ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc (0:ℝ) 2)
    (hC : 512 ≤ C) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : E₀ G.vacuum = G.vacuum) (hi : conjugate E₀ D₁ ≤ D₁)
    {z : V₀} (hz : z.val ∈ C₀)
    (hx : U₀ (-τ₀) (P.map z.val) ∈ range (A₁ r)) (y : H) :
    ⟪C^d • P.map z.val,Carry.push u v u v hf hi y⟫_ℂ =
      R^d • ⟪Cone.inverse J₀ (scaling b₀) P₀ r (U₀ (-τ₀) (P.map z.val)),y⟫_ℂ := by
  have h₀ : 0 < C := by linarith only [hC]
  have hh (X Y : Row.self D₁) (hxy : X₀ (X.val G.vacuum) = Y.val G.vacuum) :
      ⟪P.map z.val,Row.quarter u v Y⟫_ℂ = (R/C)^d • ⟪P.map z.val,Row.quarter u v X⟫_ℂ :=
    Timelike.result (l := ⟨R/C,div_pos hR.1 h₀⟩) h hν hS hp hQ P g hg hk u v K f b₀
      hpos (time_small hs hu hR hC) X Y hxy hz
  have he := Cone.orbit u v q (heats b₀ f) hr (scale_fixed b₀ r) (shrink f b₀ hr)
    hf hi (principal u v f b₀ hs hu.1 hR.1 h₀ hr.1) hh hx y
  rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,he,smul_smul,
    Real.div_rpow hR.1.le h₀.le,mul_div_cancel₀ _ (Real.rpow_pos_of_pos h₀ d).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
