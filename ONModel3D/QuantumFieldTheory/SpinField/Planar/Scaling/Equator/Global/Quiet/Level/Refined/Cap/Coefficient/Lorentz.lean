module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The return from the local boosted coordinate system to one common enclosing chart incurs the conformal weight times the spin factor, independently of the enclosing radius. -/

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

variable {P} (f : Space G T V) (b₀ : Speed G T) (K : Kinematics G)
local notation "Z₀" => scaling b₀ (log (R/C))
local notation "U₀" => (Boost.lorentz G V σ w θ)⁻¹ * Z₀

theorem untwist (G : Ground H) (V : ℝ → Motion H) (σ w θ : ℝ) :
    (Boost.lorentz G V σ w θ)⁻¹ =
      (V (θ-π/2))⁻¹ * (boostAt G.vacuum (G.net.cut 0) (exp (-(σ*log w))) * (V (π/2))⁻¹) := by
  rw [Boost.lorentz,mul_inv_rev,mul_inv_rev,reciprocal]

include f K in
theorem room (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R)
    (hc : 16*R ≤ w*C) (θ : ℝ) :
    conjugate ((Boost.lorentz G V σ w θ)⁻¹ * Z₀) D₁ ≤ D₁ := by
  rw [untwist,mul_assoc,mul_assoc]
  refine Carry.product (path K f b₀ hs hw h₁ hR hc _ ?_) (reverse f _)
  rw [abs_neg]
  exact (lt_add_one _).le

include f K h hν hS hp hQ g hg hk in
theorem Priced.lorentz (hw' : Rotations C₀)
    (hV : ∀ θ : ℝ, ∀ z ∈ C₀, V θ (P.map z) =
      P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ z))
    (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R)
    (hc : 16*R ≤ w*C) (θ : ℝ)
    (hp' : ∀ b : Scalar.Test Q c,
      Z₀ (j (Pose.near a 0 (ratio hw h₁ hR hc).2.1 b).wave) = j b.wave)
    (hy : y ∈ L₀) (hb : 0 ≤ b) (hh : Priced P d m b y) :
    ∀ (hf : ((Boost.lorentz G V σ w θ)⁻¹ * Z₀) G.vacuum = G.vacuum)
      (hi : conjugate ((Boost.lorentz G V σ w θ)⁻¹ * Z₀) D₁ ≤ D₁),
      Priced P d m (2 * (b*(R/C)^d) * exp (m * |σ*log w|)) (Carry.push u v u v hf hi y) := by
  have hr := (ratio hw h₁ hR hc).2
  rw [untwist,mul_assoc,mul_assoc]
  intro hf hi
  let F := (V (π/2))⁻¹ * Z₀
  let t := -(σ*log w)
  have hF : F G.vacuum = G.vacuum :=
    (congrArg (V (π/2)).symm (scale_fixed b₀ (R/C))).trans (fixed f (π/2))
  have hI := start f b₀ hr (π/2)
  have h₂ := hh.beginning h g hg hk u v f b₀ hw' hy hV hr hp' (π/2) hF
  have hr' := hr.1
  have hM (τ : ℝ) (hτ : |τ| ≤ |t|+1) :
      conjugate (M₀ (exp τ)*F) D₁ ≤ D₁ :=
    path K f b₀ hs hw h₁ hR hc _ (by simpa only [t,abs_neg] using hτ)
  have hU : (M₀ (exp t)*F) G.vacuum = G.vacuum :=
    (congrArg (M₀ (exp t)) hF).trans (shift G t)
  have hu := hM t (lt_add_one _).le
  have h₃ := h₂.boost h hν hS hp hQ g hg hk u v hw' hF hI hy (by positivity) hM hU hu
  have h₄ := Carry.push_mem u v u v hU hu hy
  rw [Carry.combine u v u v u v hU (fixed f (θ-π/2)) hu (reverse f _) hf hi rfl hy]
  have h₅ := h₃.undo u v f hw' h₄ hV (θ-π/2)
  simpa only [t,abs_neg] using h₅

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
