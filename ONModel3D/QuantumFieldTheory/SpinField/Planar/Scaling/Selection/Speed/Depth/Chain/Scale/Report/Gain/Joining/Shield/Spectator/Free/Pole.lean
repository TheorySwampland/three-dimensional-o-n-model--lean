module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bring the pole to infinity while fixing the differential at the center. The reflected face has a formula regular in the inverse distance of the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation QFTInfra.CFT Filter Matrix
open Critical Network NonGaussian
open Network.Mobius (Motion Ball face up face_center face_weight face_pole Far flip_orth)
open Stress (Tensor)
open Stress.Geometry (radius_sq)
open scoped Topology

variable {c x : Point 2} {ρ : ℝ}

def chart (c : Point 2) (ρ : ℝ) (hρ : 0 < ρ) : Motion :=
  (face c ρ 1 hρ).carry Mobius.flip flip_orth 0

theorem chart_center (c : Point 2) (hρ : 0 < ρ) :
    (chart c ρ hρ).map c = 0 ∧ (chart c ρ hρ).weight c = 1 ∧
    QFTInfra.Foundation.radius ((chart c ρ hρ).pole - c) = ρ := by
  have hσ : (1:ℝ)^2 = 1 := one_pow _
  refine ⟨?_,face_weight hρ hσ,face_pole hρ hσ⟩
  rw [chart,Motion.carry_map,face_center hρ hσ,mulVec_zero,add_zero]

private theorem radius_shift (u : Point 2) (ρ : ℝ) :
    QFTInfra.Foundation.radius (u - ρ • up)^2 = QFTInfra.Foundation.radius u^2 - 2*ρ*u 2 + ρ^2 := by
  have h₁ : u ⬝ᵥ up = u 2 := by rw [up,dotProduct_single,mul_one]
  have h₂ : up ⬝ᵥ up = 1 := by rw [← radius_sq,Mobius.radius_up,one_pow]
  rw [radius_sq,radius_sq]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,h₁,h₂,
    dotProduct_comm up u]
  ring

def factor (t : ℝ) (u : Point 2) := QFTInfra.Foundation.radius u ^ 2 * t^2 - 2 * t * u 2 + 1

theorem chart_weight (hρ : 0 < ρ) (c x : Point 2) :
    (chart c ρ hρ).weight x = (factor ρ⁻¹ (x-c))⁻¹ := by
  change ρ^2 / QFTInfra.Foundation.radius (x - (c + (1*ρ) • up))^2 = _
  rw [one_mul,← sub_sub,radius_shift,← inv_div]
  congr 1
  unfold factor
  field_simp

theorem chart_map (hρ : 0 < ρ) (hx : x ≠ (chart c ρ hρ).pole) :
    (chart c ρ hρ).map x =
      (chart c ρ hρ).weight x • (x-c - (ρ⁻¹ * QFTInfra.Foundation.radius (x-c)^2) • up) := by
  let u := x - c
  have hq : x - (chart c ρ hρ).pole = u - ρ • up := by
    change x - (c + (1*ρ) • up) = x - c - ρ • up
    rw [one_mul,sub_sub]
  have hd := (Motion.offset hx).ne'
  rw [hq] at hd
  have hD : QFTInfra.Foundation.radius (u - ρ • up)^2 ≠ 0 := pow_ne_zero _ hd
  have hm : (chart c ρ hρ).map x =
      Mobius.flip *ᵥ (ρ • up + ρ^2 • inversion (u - ρ • up)) := by
    rw [chart,Motion.carry_map,add_zero]
    change Mobius.flip *ᵥ ((1*ρ) • up + ρ^2 • (1 : Tensor) *ᵥ
      inversion (x - (chart c ρ hρ).pole)) = _
    rw [one_mul,one_mulVec,hq]
  rw [hm,Motion.weight,hq,inversion]
  change _ = (ρ^2 / QFTInfra.Foundation.radius (u - ρ • up)^2) • (u - (ρ⁻¹ * QFTInfra.Foundation.radius u^2) • up)
  have h := radius_shift u ρ
  generalize QFTInfra.Foundation.radius (u - ρ • up) = d at h hd hD ⊢
  funext i
  rw [Mobius.flip,mulVec_diagonal]
  fin_cases i <;> simp [up,Pi.smul_apply] <;> field_simp
  linear_combination -h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
