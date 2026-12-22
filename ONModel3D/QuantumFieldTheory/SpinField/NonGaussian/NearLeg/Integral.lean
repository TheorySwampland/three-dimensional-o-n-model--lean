module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Law
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! Transfer from finitely many mark values to a general finite law.
No product assumption is made on the underlying measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {A : Finset Site} {m R : ℕ} {B ρ : ℝ}
  {w : Site → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]

namespace MarkedLaw

theorem average_one (h : MarkedLaw μ w A m R ρ B) (n : ℕ) :
    h.average n 1 = μ.real Set.univ := by
  rw [average_eq]
  simp only [Pi.one_apply,integral_const,smul_eq_mul,mul_one]

theorem tendsto_moment (h : MarkedLaw μ w A m R ρ B) (k : ℕ) :
    Tendsto (fun n => h.average n ((∑ x ∈ A, read A n x)^k)) atTop
      (𝓝 (∫ s, (∑ x ∈ A, w x s)^k ∂μ)) := by
  simp only [average_eq,Pi.pow_apply,Finset.sum_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ => (A.card : ℝ)^k)
    (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => ?_)
  · exact ((A.measurable_sum
      (f := fun x => read A n x ∘ h.round n)
      (fun x _ => (measurable_of_countable (read A n x)).comp (h.measurable_round n))).pow_const k).aestronglyMeasurable
  · have hn : 0 ≤ ∑ x ∈ A, read A n x (h.round n s) :=
      Finset.sum_nonneg fun _ hx => (read_mem n hx _).1
    have hu := A.sum_le_card_nsmul (fun x => read A n x (h.round n s)) (1:ℝ)
      (fun _ hx => (read_mem n hx _).2)
    rw [nsmul_eq_mul,mul_one] at hu
    rw [Real.norm_of_nonneg (pow_nonneg hn _)]
    exact pow_le_pow_left₀ hn hu k
  · exact (tendsto_finsetSum A fun _ hx => h.read_tendsto hx s).pow k

end MarkedLaw

/-- The first and third moments use the same separated-moment
hypothesis. A bounded total mass suffices at every volume. -/
theorem integral_lower (hm : 0 < m) (hg : 3 < (3-ρ) * (m : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Finset Site} {R : ℕ} {U Z : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
        {w : Site → Ω → ℝ},
      0 < R → A ⊆ box R → 0 < U → 0 < Z →
      MarkedLaw μ w A m R ρ (Z * ((R:ℝ)^ρ * U)^m) →
      ∀ k ≤ m, (∫ s, (∑ x ∈ A, w x s)^k ∂μ) ≤
        (μ.real Set.univ + K) * (Z^(1 / (m:ℝ)) * ((R:ℝ)^3 * U))^k := by
  obtain ⟨L,C,s⟩ := exists_scale hg
  have hC := s.pos
  have hL : 0 < L := lt_of_lt_of_le (by decide) s.two
  refine ⟨C * (L:ℝ)^((3-ρ)*m), by positivity,?_⟩
  intro A R U Z μ _ w hR hA hU hZ hw k hk
  apply le_of_tendsto (hw.tendsto_moment k)
  refine Eventually.of_forall fun n => ?_
  rw [← hw.average_one n]
  exact s.lower hm hR hA hU hZ (hw.average_mono n) (hw.rounded n) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
