module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Unit
import Mathlib.Tactic.Positivity

/-! A physical price on unit-energy tests bounds every magnetic primary of the same energy, with the norm of that primary as the only additional factor. -/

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

open Thermal.Dose.Transport.Physical (unit_mem)

theorem norm_map {v : E} (hv : v ∈ C₀) : ‖P.map v‖ = ‖v‖ := by
  have he := P.gram v hv v hv
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (by
    rw [Complex.ofReal_pow]; exact he))

def Costs (d b : ℝ) (y : H) : Prop :=
  ∀ v : Primary G₀ Δ d, v.val ∈ C₀ → ‖⟪P.map v.val,y⟫_ℂ‖ ≤ b * ‖v‖

theorem estimate {A : H →L[ℂ] H} {z : H}
    (he : A z = exp (-d) • z)
    (hy : ∀ w : H, ‖w‖ ≤ 1 → A w = exp (-d) • w → ‖⟪y,w⟫_ℂ‖ ≤ b) :
    ‖⟪z,y⟫_ℂ‖ ≤ b * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have he' : A (‖z‖⁻¹ • z) = exp (-d) • ‖z‖⁻¹ • z := by
    rw [← Complex.coe_smul,map_smul,he,Complex.coe_smul,smul_comm,Complex.coe_smul]
  have hh := hy _ (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']) he'
  rw [← Complex.coe_smul,inner_smul_right,norm_mul,Complex.norm_real] at hh
  rw [← inner_conj_symm,Complex.norm_conj]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp] at hh
  exact hh.trans_eq (mul_comm ..)

theorem costs (h : Joint Q) {A : H →L[ℂ] H}
    (hA : Mode.Action a j ⟨unit_mem.1,unit_mem.2.le⟩ A)
    (hy : ∀ w : H, ‖w‖ ≤ 1 → A w = exp (-d) • w → ‖⟪y,w⟫_ℂ‖ ≤ b) :
    Costs P d b y := by
  intro v hv
  have he := P.unit_eigen h hv (primary_mem.mp v.property).1 ⟨unit_mem.1,unit_mem.2.le⟩ hA
  exact (estimate he hy).trans_eq (congrArg (b * ·) (norm_map P hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
