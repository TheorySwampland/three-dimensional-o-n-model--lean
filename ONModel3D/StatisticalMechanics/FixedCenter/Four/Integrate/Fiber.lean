module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Definition
import Mathlib.Tactic

/-! Recover the arrow-averaged measure of one label set by Tonelli's
theorem, before performing any signed integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {t : E → ℝ} {F : World N V E m → ℝ}
variable [DecidableEq V] {T : World N V E m → ℝ≥0∞}

theorem lintegral_component (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ)
    (z : Mark E) (hT : Measurable T) :
    (∫⁻ ω, T ω ∂component G t m Δ C K R z) =
      ∫⁻ p, ENNReal.ofReal (share G t Δ C K R z p) * T (Fill.replaceWorld G z.2 p.1 p.2)
        ∂(G.law m Δ).prod (Fill.freshWorld G m Δ) := by
  have hs := Fill.measurable_replaceWorld G m z.2
  rw [component,lintegral_map hT hs]
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_share G t m Δ C K R z).ennreal_ofReal (hT.comp hs)

theorem tsum_component (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (I : Finset E) (hT : Measurable T) :
    (∑' n, ∫⁻ ω, T ω ∂component G t m Δ C K R (n,I)) =
      ∫⁻ p, ENNReal.ofReal (Tilted.density G t Δ p.1 * Resample.select G t Δ C K R p.1 I) *
        ENNReal.ofReal (Fill.worldWeight G Δ C R I p.2) * T (Fill.replaceWorld G I p.1 p.2)
        ∂(G.law m Δ).prod (Fill.freshWorld G m Δ) := by
  have hm := hT.comp (Fill.measurable_replaceWorld G m I)
  simp only [lintegral_component G t Δ C K R _ hT]
  rw [← lintegral_tsum (f := fun n (p : Pair N V E m) =>
    ENNReal.ofReal (share G t Δ C K R (n,I) p) * T (Fill.replaceWorld G I p.1 p.2))
    (fun n => (((measurable_share G t m Δ C K R (n,I)).ennreal_ofReal).mul hm).aemeasurable)]
  exact lintegral_congr fun p => by rw [ENNReal.tsum_mul_right,tsum_share G t hΔ]

theorem fiber (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (I : Finset E) (hT : Measurable T) :
    (∑' n, ∫⁻ ω, T ω ∂component G t m Δ C K R (n,I)) =
      ∫⁻ x, ENNReal.ofReal (Tilted.density G t Δ x * Resample.select G t Δ C K R x I) *
        (∫⁻ y, T (Fill.replaceWorld G I x y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ := by
  have ht := ((Tilted.measurable_density G t m Δ).mul
    ((Resample.plan G t C K R hΔ m).measurable I)).ennreal_ofReal
  have hw := (Fill.measurable_worldWeight G m Δ C R I).ennreal_ofReal
  have hm := hT.comp (Fill.measurable_replaceWorld G m I)
  have hp : Measurable (fun p : Pair N V E m =>
      ENNReal.ofReal (Tilted.density G t Δ p.1 * Resample.select G t Δ C K R p.1 I) *
        ENNReal.ofReal (Fill.worldWeight G Δ C R I p.2) * T (Fill.replaceWorld G I p.1 p.2)) :=
    ((ht.comp measurable_fst).mul (hw.comp measurable_snd)).mul hm
  rw [tsum_component G t hΔ C K R I hT,lintegral_prod _ hp.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hy : Measurable (fun y => T (Fill.replaceWorld G I x y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [Fill.refill,lintegral_withDensity_eq_lintegral_mul _ hw hy]
  simp only [Pi.mul_apply,mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
