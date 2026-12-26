module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Estimate
import Mathlib.Tactic

/-! The two transformed pair integrals give the annular comparison
for the observed law. Integrability on the inner band follows from
integrability of the test on the outer band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R h A P : ℝ} {t : E → ℝ}
  {f : World N V E m → Snapshot N V E} {r F H : Snapshot N V E → ℝ}

theorem realize {X : Type} [MeasurableSpace X] {μ : Measure X} {l u : X → ℝ}
    {S U : Set X} {B : ℝ} (hl : Measurable l) (hl₀ : ∀ x, 0 ≤ l x)
    (hu₀ : ∀ x, 0 ≤ u x) (hi : IntegrableOn u U μ) (hB : 0 ≤ B)
    (he : (∫⁻ x in S, ENNReal.ofReal (l x) ∂μ) ≤
      ENNReal.ofReal B * ∫⁻ x in U, ENNReal.ofReal (u x) ∂μ) :
    IntegrableOn l S μ ∧ (∫ x in S, l x ∂μ) ≤ B * ∫ x in U, u x ∂μ := by
  have hu' := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu₀)
  rw [← hu', ← ENNReal.ofReal_mul hB] at he
  have hl' : IntegrableOn l S μ :=
    (lintegral_ofReal_ne_top_iff_integrable hl.aestronglyMeasurable
      (ae_of_all _ hl₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  refine ⟨hl',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hl' (ae_of_all _ hl₀)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (integral_nonneg hu₀))).mp he

theorem compare (hv : Resample.Valid G t m Δ C R) (hf : Measurable f) (hr : Measurable r)
    (hF : Measurable F) (hH : Measurable H) (hF₀ : ∀ x, 0 ≤ F x) (hH₀ : ∀ x, 0 ≤ H x)
    (hi : Integrable H ((Resample.law G t m Δ C K R).map f)) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hs : Shift G t Δ C K R f r F H h P A) :
    Annulus.Compare ((Resample.law G t m Δ C K R).map f) r F H h (2*P*A) := by
  intro y hy hy' δ hδ hδ'
  exact (realize hF hF₀ hH₀ hi.integrableOn (by positivity)
    (estimate hv hf hr hF hH hP hA hs hy hy' hδ hδ')).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands
end
