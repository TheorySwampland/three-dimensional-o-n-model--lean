module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction

/-! Conditional factorization passes to the limiting observation
when each factor and its prediction converge in mean square. The
product itself only needs to converge in mean absolute error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Filter MeasureTheory Transfer
open scoped Topology

variable {Ω : Type*} {J : MeasurableSpace Ω} [m : MeasurableSpace Ω] {ρ : Measure Ω}
    {u : ℕ → MeasurableSpace Ω}
    {P Q : ℕ → Ω → ℝ} {X Y : Ω → ℝ}

theorem integral_pair (hP : Square ρ P X) (hQ : Square ρ Q Y) (s : Set Ω) :
    Tendsto (fun n => ∫ x in s, (P n * Q n) x ∂ρ) atTop
      (𝓝 (∫ x in s, (X * Y) x ∂ρ)) := by
  have hv := hP.product hQ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hv.2)
  have h₁ : Integrable (P n * Q n) ρ := (hP.varying n).integrable_mul (hQ.varying n)
  have h₂ : Integrable (X * Y) ρ := hP.fixed.integrable_mul hQ.fixed
  rw [← integral_sub' h₁.integrableOn h₂.integrableOn,Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral (hv.1 n).abs (.of_forall fun _ => abs_nonneg _))

variable [IsProbabilityMeasure ρ]

theorem projected (hP : Square ρ P X)
    (h : Tendsto (fun n => ∫ ω, ((ρ[X | u n]) ω - (ρ[X | J]) ω)^2 ∂ρ) atTop (𝓝 0)) :
    Square ρ (fun n => ρ[P n | u n]) (ρ[X | J]) := by
  refine ⟨hP.fixed.condExp one_le_two,fun n => (hP.varying n).condExp one_le_two,?_⟩
  have ht := (hP.limit.add h).const_mul (3:ℝ)
  rw [zero_add,mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have hb := Strong.Coupling.chain ((hP.varying n).condExp (m := u n) one_le_two)
    (hP.fixed.condExp (m := u n) one_le_two) (hP.fixed.condExp (m := u n) one_le_two)
    (hP.fixed.condExp (m := J) one_le_two)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero,add_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add
    (Strong.Extension.contraction (u n) (hP.varying n) hP.fixed) le_rfl) (by norm_num))

theorem limit_pair (hu : ∀ n, u n ≤ m) (hj : ∀ n, J ≤ u n)
    (hP : Square ρ P X) (hQ : Square ρ Q Y)
    (hp : Square ρ (fun n => ρ[P n | u n]) (ρ[X | J]))
    (hq : Square ρ (fun n => ρ[Q n | u n]) (ρ[Y | J]))
    (hf : ∀ n, ρ[P n * Q n | u n] =ᵐ[ρ] ρ[P n | u n] * ρ[Q n | u n]) :
    ρ[X * Y | J] =ᵐ[ρ] ρ[X | J] * ρ[Y | J] := by
  have H : J ≤ m := (hj 0).trans (hu 0)
  have hi : Integrable (ρ[X | J] * ρ[Y | J]) ρ := hp.fixed.integrable_mul hq.fixed
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq H (hP.fixed.integrable_mul hQ.fixed)
    (fun _ _ _ => hi.integrableOn) ?_
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable
  intro s hs _
  refine tendsto_nhds_unique (integral_pair hp hq s)
    ((integral_pair hP hQ s).congr fun n => ?_)
  have hi' : Integrable (P n * Q n) ρ := (hP.varying n).integrable_mul (hQ.varying n)
  rw [← setIntegral_condExp (hu n) hi' (hj n s hs)]
  exact integral_congr_ae (ae_restrict_of_ae (hf n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
