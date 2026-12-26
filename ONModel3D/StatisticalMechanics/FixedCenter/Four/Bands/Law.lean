module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Definition
import Mathlib.Tactic

/-! Both factors of the common reference law are independent fresh
worlds. The likelihood of the old world is absorbed into the integrand. -/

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

theorem lintegral_component (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ)
    (z : Mark E) {φ : World N V E m → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ ω, φ ω ∂Integrate.component G t m Δ C K R z) =
      ∫⁻ p, ENNReal.ofReal (weight G t Δ C K R z p) * φ (output G z.2 p) ∂reference G m Δ := by
  have hd : Measurable fun x : World N V E m => ENNReal.ofReal (Fill.density G x.1) :=
    ((Fill.continuous_density G).measurable.comp measurable_fst).ennreal_ofReal
  have hs := (Integrate.measurable_share G t m Δ C K R z).ennreal_ofReal
  have hf := hφ.comp (measurable_output G m z.2)
  rw [Integrate.lintegral_component G t Δ C K R z hφ, Fill.law_eq,
    prod_withDensity_left hd]
  refine (lintegral_withDensity_eq_lintegral_mul (reference G m Δ) (hd.comp measurable_fst)
    (hs.mul hf)).trans ?_
  refine lintegral_congr fun p => ?_
  rw [weight, ENNReal.ofReal_mul (Fill.density_pos G _).le, mul_assoc]
  rfl

theorem lintegral_eq (hv : Resample.Valid G t m Δ C R) (K : ℝ) {φ : World N V E m → ℝ≥0∞}
    (hφ : Measurable φ) :
    (∫⁻ ω, φ ω ∂Resample.law G t m Δ C K R) =
      ∑' z, ∫⁻ p, ENNReal.ofReal (weight G t Δ C K R z p) * φ (output G z.2 p) ∂reference G m Δ := by
  rw [Integrate.law_eq_sum hv, lintegral_sum_measure]
  exact tsum_congr fun z => lintegral_component G t Δ C K R z hφ

theorem lintegral_map_eq (hv : Resample.Valid G t m Δ C R) (K : ℝ) (hf : Measurable f)
    {φ : Snapshot N V E → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, φ x ∂(Resample.law G t m Δ C K R).map f) =
      ∑' z, ∫⁻ p, ENNReal.ofReal (weight G t Δ C K R z p) * φ (f (output G z.2 p))
        ∂reference G m Δ := by
  rw [lintegral_map hφ hf]
  exact lintegral_eq hv K (hφ.comp hf)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands
end
