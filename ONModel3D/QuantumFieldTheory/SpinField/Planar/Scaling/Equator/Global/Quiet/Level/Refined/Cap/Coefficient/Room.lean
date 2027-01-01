module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Inside
import Mathlib.Tactic.Linarith

/-! At a large enough common scale the full path of the inverse local boost stays inside the unit disk, including its endpoints. -/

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


theorem rotation (f : Space G T V) (θ : ℝ) :
    conjugate (V θ) D₁ = D₁ := by rw [Timelike.disk_one]; exact Boost.rotate_disk f _ _

theorem reverse (f : Space G T V) (θ : ℝ) :
    conjugate (V θ)⁻¹ D₁ ≤ D₁ := by rw [Timelike.disk_one]; exact (Boost.reverse_disk f _ _).le

theorem fixed (f : Space G T V) (θ : ℝ) : (V θ)⁻¹ G.vacuum = G.vacuum :=
  (V θ).symm_apply_eq.mpr (f.turn θ).vacuum.symm

variable (G)

theorem shift (t : ℝ) : M₀ (exp t) G.vacuum = G.vacuum := by
  rw [boostAt_eq G.base,unitary_vacuum]

theorem base : M₀ (exp 0) = 1 := by
  rw [boostAt_eq G.base,Real.log_exp,unitary_zero]

theorem reciprocal (t : ℝ) :
    (M₀ (exp t))⁻¹ = M₀ (exp (-t)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [boostAt_eq G.base,boostAt_eq G.base,Real.log_exp,Real.log_exp,
    ← unitary_add,neg_add_cancel,unitary_zero]

variable {G}

theorem ratio (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R)
    (hc : 16*R ≤ w*C) : 0 < C ∧ R/C ∈ Ioc (0:ℝ) 1 := by
  have hC : 0 < C := pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<16) hR).trans_le hc) hw.le
  exact ⟨hC,div_pos hR hC,(div_le_one hC).mpr
    (by linarith only [hR,hc,mul_le_of_le_one_left hC.le h₁])⟩

theorem shrink (f : Space G T V) (b₀ : Speed G T) (hr : r ∈ Ioc (0:ℝ) 1) :
    conjugate (scaling b₀ (log r)) D₁ ≤ D₁ := by
  rw [Timelike.disk_one,disk_dilate b₀ f _ _,Real.exp_log hr.1,mul_one]
  exact G.net.mono (Rigid.Special.Axis.Dilation.core_mono hr.2)

theorem path (K : Kinematics G) (f : Space G T V) (b₀ : Speed G T)
    (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R) (hc : 16*R ≤ w*C)
    (θ : ℝ) (ht : |t| ≤ |σ*log w|+1) :
    conjugate (M₀ (exp t) * ((V θ)⁻¹ * scaling b₀ (log (R/C)))) D₁ ≤ D₁ := by
  rw [← mul_assoc,Timelike.disk_one]
  exact Boost.enclosed K f b₀ hs hw h₁ hR hc θ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
