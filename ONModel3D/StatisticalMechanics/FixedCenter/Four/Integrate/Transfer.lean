module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Law
import Mathlib.Tactic

/-! Transfer joint integrability to every weighted product integral and
remove the common denominator before summing signed observations. -/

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

variable [DecidableEq V]

omit [DecidableEq V] in
theorem share_mul_mass (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ)
    (z : Mark E) (p : Pair N V E m) (x : ℝ) :
    share G t Δ C K R z p * x * Tilted.mass G t =
      x * Label.density G Δ C K R t z.1 z.2 p.1 p.2 := by
  rw [mul_right_comm,share,div_mul_cancel₀ _ (Tilted.mass_pos G t).ne',mul_comm]

theorem integrable_part (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) (z : Mark E) :
    Integrable (fun p => F (Fill.replaceWorld G z.2 p.1 p.2) * Label.density G Δ C K R t z.1 z.2 p.1 p.2)
      ((G.law m Δ).prod (Fill.freshWorld G m Δ)) := by
  have hi := integrable_component h hf z
  rw [component] at hi
  have hm := hi.comp_measurable (Fill.measurable_replaceWorld G m z.2)
  have hu := (integrable_withDensity_iff_integrable_smul'
    (measurable_share G t m Δ C K R z).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hm
  refine (hu.mul_const (Tilted.mass G t)).congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (share_nonneg G t h.size C K R z p),smul_eq_mul,share_mul_mass]
  rfl

theorem integral_part (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) (z : Mark E) :
    (∫ p, F (Fill.replaceWorld G z.2 p.1 p.2) * Label.density G Δ C K R t z.1 z.2 p.1 p.2
      ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)) =
      (∫ ω, F ω ∂component G t m Δ C K R z) * Tilted.mass G t := by
  have hi := integrable_component h hf z
  rw [component] at hi ⊢
  rw [integral_map (Fill.measurable_replaceWorld G m z.2).aemeasurable hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_share G t m Δ C K R z).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (share_nonneg G t h.size C K R z p),smul_eq_mul,share_mul_mass]
  rfl

theorem hasSum (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) :
    HasSum (fun z : Mark E => ∫ p, F (Fill.replaceWorld G z.2 p.1 p.2) * Label.density G Δ C K R t z.1 z.2 p.1 p.2
        ∂(G.law m Δ).prod (Fill.freshWorld G m Δ))
      ((∫ ω, F ω ∂Resample.law G t m Δ C K R) * Tilted.mass G t) :=
  ((hasSum_component h hf).mul_right (Tilted.mass G t)).congr_fun (integral_part h hf)

theorem integral (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) :
    (∫ ω, F ω ∂Resample.law G t m Δ C K R) =
      (∑' z : Mark E, ∫ p, F (Fill.replaceWorld G z.2 p.1 p.2) * Label.density G Δ C K R t z.1 z.2 p.1 p.2
        ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)) / Tilted.mass G t :=
  (eq_div_iff (Tilted.mass_pos G t).ne').mpr (hasSum h hf).tsum_eq.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
