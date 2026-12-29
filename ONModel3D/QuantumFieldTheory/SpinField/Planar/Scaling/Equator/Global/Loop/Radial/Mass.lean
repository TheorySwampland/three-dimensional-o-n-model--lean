module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Triangle
public import UniqueCFT.Entropy.Loop.Fillet.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The mean over cuts recovers the normal deformation weight of
the isolated fillet. Its strip term is exactly the weight mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

variable {p : ℝ → ℝ} {L a r c σ : ℝ}
open UniqueCFT.Entropy.Sweep.Shoulder

theorem split_integrable (hl : 0 ≤ L) (hp : IntegrableOn p (Icc 0 L)) (r c σ : ℝ) :
    IntervalIntegrable (split p r c σ) volume 0 L :=
  (((bend_integrable hl hp).const_mul _).add
    ((continuous_sin.intervalIntegrable 0 L).mul_const _)).sub
    ((intervalIntegrable_const.sub (continuous_cos.intervalIntegrable 0 L)).const_mul _)

theorem tangent_moment (hl : L ∈ Ioc 0 (1/2:ℝ)) :
    sin L + tan (L/2)*(1-cos L) = 2*tan (L/2) := by
  rw [Fillet.cos_half_ratio hl,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp
  ring

theorem split_integral (hl : L ∈ Ioc 0 (1/2:ℝ))
    (hp : IntegrableOn p (Icc 0 L)) (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x)
    (hf : r * (∫ θ in (0:ℝ)..L, sin θ * p θ) + sin L * c = σ * (1 - cos L)) :
    (∫ a in (0:ℝ)..L, split p r c σ a) =
      σ * (2*tan (L/2)-L) - r * ∫ θ in (0:ℝ)..L, filletWeight L θ * p θ := by
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 L := intervalIntegrable_const
  have hc := continuous_cos.intervalIntegrable (μ := volume) 0 L
  have hs := continuous_sin.intervalIntegrable (μ := volume) 0 L
  have h₁ := ((bend_integrable hl.1.le hp).const_mul r).add (hs.mul_const c)
  have h₂ : (∫ θ in (0:ℝ)..L, filletWeight L θ * p θ) =
      tan (L/2) * (∫ θ in (0:ℝ)..L, sin θ * p θ) -
        ∫ θ in (0:ℝ)..L, (1 - cos θ) * p θ := by
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hl.1.le).mpr hp
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      ((hi'.continuousOn_mul continuous_sin.continuousOn).const_mul _)
      (hi'.continuousOn_mul (show ContinuousOn (fun x => 1 - cos x) (uIcc 0 L) by fun_prop))]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [filletWeight]
    ring
  have hw := Fillet.half_weight ⟨hl.1.le,hl.2⟩
  unfold split
  rw [intervalIntegral.integral_sub h₁ ((hi.sub hc).const_mul _),
    intervalIntegral.integral_add ((bend_integrable hl.1.le hp).const_mul _)
      (hs.mul_const _),intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hc,
    intervalIntegral.integral_const,integral_cos,integral_sin,cos_zero,sin_zero,smul_eq_mul,
    bend_integral hl.1.le hp hm,h₂]
  linear_combination tan (L/2) * hf + c * hw + σ * tangent_moment hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
