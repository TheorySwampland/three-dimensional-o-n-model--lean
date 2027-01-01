module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Result
import Mathlib.Tactic.Linarith

/-! A boost of a row supported in a smaller disk can be priced throughout the path, with the spin exponent of the selected primary even when the boost does not preserve the unit disk. -/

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

variable {P}

include h hν hS hp hQ g hg hk in
theorem Priced.boost (hw : Rotations C₀)
    (hv : U G.vacuum = G.vacuum) (hi : conjugate U D₁ ≤ D₁)
    (hy : y ∈ L₀) (hb : 0 ≤ b) (hh : Priced P d m b (Carry.push u v u v hv hi y))
    (hm : ∀ τ, |τ| ≤ |t|+1 → conjugate (M₀ (exp τ)*U) D₁ ≤ D₁)
    (h₁ : (M₀ (exp t)*U) G.vacuum = G.vacuum)
    (h₂ : conjugate (M₀ (exp t)*U) D₁ ≤ D₁) :
    Priced P d m (2 * b * exp (m * |t|)) (Carry.push u v u v h₁ h₂ y) := by
  let J := Ioo (-(|t|+1)) (|t|+1)
  have ht : t ∈ J := abs_lt.mp (lt_add_one _)
  have h₀ : (0:ℝ) ∈ J := abs_lt.mp (by rw [abs_zero]; positivity)
  have hs (τ : ℝ) (hτ : τ ∈ J) := hm τ (abs_lt.mpr hτ).le
  refine hh.combine hb hw fun z hz F R hF hR he => ?_
  refine Carry.path_read (W := fun τ => M₀ (exp τ)) u v (base G) hv (shift G)
    h₀ ht hs hi (fun x => ⟪P.map (F t).val,x⟫_ℂ +
      Complex.I * ⟪P.map (R t).val,x⟫_ℂ) (by fun_prop) ?_ hy h₁
  intro p Y hY
  exact Rapidity.result s h hν hS hp hQ a P g hg hk u v Y hY isOpen_Ioo
    isPreconnected_Ioo h₀ ht hz hF hR he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
