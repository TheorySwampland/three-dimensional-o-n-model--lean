module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Result
import Mathlib.Tactic

/-! The scale from integrating the auxiliary spins cancels between
the numerator and denominator of both readouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open MeasureTheory ExternalField Filter
open LeeYang (mean)
open Response (Z avg)
open scoped Topology

variable {N : ℕ+} {K I : Type} [Fintype K] [Fintype I]

theorem partition_eq (H : (I → Spin N) → ℝ) (f : (I → Spin N) → ℂ) :
    Z H f = integral H (fun σ => Complex.exp (f σ)) := by
  simp only [Z, integral, Complex.exp_add, Complex.ofReal_exp,
    mul_comm (Complex.exp (f _))]

theorem avg_eq (H : (I → Spin N) → ℝ) (f X : (I → Spin N) → ℂ) :
    avg H f X =
      integral H (fun σ => X σ * Complex.exp (f σ)) /
        integral H (fun σ => Complex.exp (f σ)) := by
  rw [avg, partition_eq]
  simp only [integral, Complex.exp_add, Complex.ofReal_exp, mul_assoc,
    mul_comm (Complex.exp (f _))]

theorem avg_limit (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) {f X : Pattern N Λ → ℂ} (hf : Continuous f) (hX : Continuous X)
    (hne : Z (Wire.action β a Λ w J) f ≠ 0) :
    Tendsto (fun n : ℕ =>
      avg (lift β a Λ w J n) (includeLeft K f) (includeLeft K X))
      atTop (𝓝 (avg (Wire.action β a Λ w J) f X)) := by
  have he := Complex.continuous_exp.comp hf
  rw [partition_eq] at hne
  rw [avg_eq]
  refine ((integral_limit β a Λ w J (hX.mul he)).div
    (integral_limit β a Λ w J he) hne).congr fun n => ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (scale_ne K a n), avg_eq]
  rfl

theorem mean_limit (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) {F : Pattern N Λ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => mean (lift β a Λ w J n) (includeLeft K F))
      atTop (𝓝 (mean (Wire.action β a Λ w J) F)) := by
  have ht : Tendsto (fun n : ℕ =>
      avg (lift β a Λ w J n) 0 (fun σ => ((includeLeft K F σ : ℝ) : ℂ))) atTop
      (𝓝 (avg (Wire.action β a Λ w J) 0 (fun σ => (F σ : ℂ)))) :=
    avg_limit β a Λ w J (f := 0) continuous_const (Complex.continuous_ofReal.comp hF)
      (Response.Z_zero_ne (wire_continuous β a Λ w J))
  simp only [Denominator.avg_zero] at ht
  exact (Complex.continuous_re.tendsto _).comp ht

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
end
