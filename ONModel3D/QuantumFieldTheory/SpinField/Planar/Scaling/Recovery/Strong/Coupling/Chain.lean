module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Row
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! A three-term squared-error estimate for transferring a
finite-record approximation from the approximants to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling

open Critical Filter MeasureTheory
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}

theorem chain {z x y p : Ξ → ℝ}
    (hz : MemLp z 2 ρ) (hx : MemLp x 2 ρ) (hy : MemLp y 2 ρ) (hp : MemLp p 2 ρ) :
    (∫ ξ, (z ξ - p ξ)^2 ∂ρ) ≤ 3 * (((∫ ξ, (z ξ - x ξ)^2 ∂ρ) +
      ∫ ξ, (x ξ - y ξ)^2 ∂ρ) + ∫ ξ, (y ξ - p ξ)^2 ∂ρ) := by
  have h₁ : Integrable (fun ξ => (z ξ - x ξ)^2) ρ := (hz.sub hx).integrable_sq
  have h₂ : Integrable (fun ξ => (x ξ - y ξ)^2) ρ := (hx.sub hy).integrable_sq
  have h₃ : Integrable (fun ξ => (y ξ - p ξ)^2) ρ := (hy.sub hp).integrable_sq
  refine (integral_mono (hz.sub hp).integrable_sq
    (((h₁.add h₂).add h₃).const_mul (3:ℝ)) (fun ξ => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [sq_nonneg ((z ξ - x ξ) - (x ξ - y ξ)),
      sq_nonneg ((x ξ - y ξ) - (y ξ - p ξ)),sq_nonneg ((y ξ - p ξ) - (z ξ - x ξ))]
  rw [integral_const_mul,integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂]

theorem row_memLp (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (b : ℕ → Cut) (j : ℕ) (u : Cell.Row j → ℝ) (hG : Measurable G) :
    MemLp (fun ξ => u (Cell.read b j (G ξ))) 2 ρ :=
  (memLp_two_iff_integrable_sq (row_measurable b j u hG).aestronglyMeasurable).mpr
    (row_square ρ b j u hG)

theorem map_error {P : Field 2 → ℝ} (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hP : Measurable P)
    (b : ℕ → Cut) (j : ℕ) (u : Cell.Row j → ℝ) :
    (∫ ξ, (u (Cell.read b j (G ξ)) - P (G ξ))^2 ∂ρ) =
      ∫ ω, (u (Cell.read b j ω) - P ω)^2 ∂μ.toMeasure := by
  have hr : Measurable (fun ω => u (Cell.read b j ω)) :=
    (measurable_of_finite u).comp (Cell.measurable_read b j)
  rw [← hlaw]
  exact (integral_map hG.aemeasurable ((hr.sub hP).pow_const 2).aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling
