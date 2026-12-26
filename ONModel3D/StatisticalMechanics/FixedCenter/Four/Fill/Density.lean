module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Normalize
import Mathlib.Tactic

/-! The original spin and center density relative to independent Haar
spins and centered Gaussian centers. The mesh noise is already
independent under the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

def likelihood (β : ℝ) (a z : ℂ) : ℝ :=
  Normal.pdf β a z / Normal.pdf β 0 z

theorem likelihood_pos (hβ : 0 < β) (a z : ℂ) : 0 < likelihood β a z :=
  div_pos (Normal.pdf_pos hβ a z) (Normal.pdf_pos hβ 0 z)

theorem continuous_likelihood (hβ : 0 < β) :
    Continuous (Function.uncurry (likelihood β)) :=
  (Normal.continuous_pdf β).div
    ((Normal.continuous_pdf_right β 0).comp continuous_snd)
    fun _ => (Normal.pdf_pos hβ _ _).ne'

theorem continuous_likelihood_right (hβ : 0 < β) (a : ℂ) : Continuous (likelihood β a) :=
  (Normal.continuous_pdf_right β a).div (Normal.continuous_pdf_right β 0)
    (fun z => (Normal.pdf_pos hβ 0 z).ne')

omit [DecidableEq V] [DecidableEq E] in
theorem continuous_coord (G : Graph N V E) (j : Center E) :
    Continuous fun x : Base N V E => likelihood G.β (G.μ x.1 j) (x.2 j) := by
  have hc : Continuous fun x : Base N V E => (G.μ x.1 j, x.2 j) :=
    (((continuous_apply j).comp G.continuous_μ).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd)
  have h := (continuous_likelihood G.pos).comp hc
  simp only [Function.comp_def, Function.uncurry] at h
  exact h

theorem likelihood_unit (hβ : 0 < β) (a : ℂ) :
    (∫⁻ z, ENNReal.ofReal (likelihood β a z) ∂Normal.gauss β 0) = 1 := by
  have hm : Measurable (likelihood β a) :=
    (continuous_likelihood_right hβ a).measurable
  have he (z : ℂ) : ENNReal.ofReal (Normal.pdf β 0 z) *
      ENNReal.ofReal (likelihood β a z) = ENNReal.ofReal (Normal.pdf β a z) := by
    rw [← ENNReal.ofReal_mul (Normal.pdf_pos hβ 0 z).le, likelihood,
      mul_div_cancel₀ _ (Normal.pdf_pos hβ 0 z).ne']
  rw [Normal.gauss_eq hβ, lintegral_withDensity_eq_lintegral_mul _
    (Normal.continuous_pdf_right _ _).measurable.ennreal_ofReal hm.ennreal_ofReal]
  simp only [Pi.mul_apply, he]
  rw [← ofReal_integral_eq_lintegral_ofReal (Normal.integrable_pdf hβ a)
    (ae_of_all _ fun z => (Normal.pdf_pos hβ a z).le), Normal.integral_pdf hβ a, ENNReal.ofReal_one]

def spare (G : Graph N V E) (I : Finset E) (x : Base N V E) :=
  ∏ j ∈ centers I, likelihood G.β (G.μ x.1 j) (x.2 j)

omit [DecidableEq V] [DecidableEq E] in
theorem continuous_spare (G : Graph N V E) (I : Finset E) :
    Continuous (spare G I) :=
  continuous_finsetProd _ fun j _ => continuous_coord G j

omit [DecidableEq V] [DecidableEq E] in
theorem spare_pos (G : Graph N V E) (I : Finset E) (x : Base N V E) : 0 < spare G I x :=
  prod_pos fun _ _ => likelihood_pos G.pos _ _

variable [Fintype V] [Fintype E]

def spinWeight (G : Graph N V E) (σ : V → Spin N) := Real.exp (G.H σ) / LeeYang.partition G.H

def density (G : Graph N V E) (x : Base N V E) :=
  spinWeight G x.1 * ∏ j, likelihood G.β (G.μ x.1 j) (x.2 j)

omit [DecidableEq V] [DecidableEq E] in
theorem continuous_density (G : Graph N V E) : Continuous (density G) :=
  ((G.continuous_H.rexp.div_const _).comp continuous_fst).mul
    (continuous_finsetProd _ fun j _ => continuous_coord G j)

omit [DecidableEq V] [DecidableEq E] in
theorem density_pos (G : Graph N V E) (x : Base N V E) : 0 < density G x :=
  mul_pos (div_pos (Real.exp_pos _) (LeeYang.partition_pos G.continuous_H))
    (prod_pos fun _ _ => likelihood_pos G.pos _ _)

omit [DecidableEq V] [DecidableEq E] in
theorem spare_unit (G : Graph N V E) (I : Finset E) :
    (∫⁻ x, ENNReal.ofReal (spare G I x) ∂fresh G) = 1 := by
  classical
  have h (σ : V → Spin N) : (∫⁻ C, ENNReal.ofReal (spare G I (σ,C))
      ∂Measure.pi fun _ : Center E => Normal.gauss G.β 0) = 1 :=
    product_one (centers I) (g := fun j z => likelihood G.β (G.μ σ j) z)
      (fun j => (continuous_likelihood_right G.pos (G.μ σ j)).measurable)
      (fun _ _ => (likelihood_pos G.pos _ _).le) (fun _ => likelihood_unit G.pos _)
  rw [fresh, lintegral_prod _ (continuous_spare G I).measurable.ennreal_ofReal.aemeasurable]
  simp only [h, lintegral_const, measure_univ, mul_one]

omit [DecidableEq V] [DecidableEq E] in
theorem fresh_eq (G : Graph N V E) : fresh G =
    (Stream.reference N V E).withDensity
      (fun x => ENNReal.ofReal (∏ j, Normal.pdf G.β 0 (x.2 j))) := by
  let μ (_ : Center E) := Normal.gauss G.β 0
  have he := pi_density (M := μ) (d := fun _ => Normal.pdf G.β 0)
    (fun _ => (Normal.continuous_pdf_right _ _).measurable)
    (fun _ _ => (Normal.pdf_pos G.pos _ _).le) (fun _ => Normal.gauss_eq G.pos _)
  have hm : Measurable fun C : Center E → ℂ => ∏ j, Normal.pdf G.β 0 (C j) :=
    Finset.measurable_prod _ fun j _ =>
      (Normal.continuous_pdf_right _ _).measurable.comp (measurable_pi_apply j)
  rw [fresh, Stream.reference, volume_pi, ← prod_withDensity_right hm.ennreal_ofReal, ← he]

omit [DecidableEq V] [DecidableEq E] in
theorem pool_eq (G : Graph N V E) :
    G.pool = (fresh G).withDensity (fun x => ENNReal.ofReal (density G x)) := by
  have hm : Measurable fun x : Base N V E => ∏ j, Normal.pdf G.β 0 (x.2 j) :=
    Finset.measurable_prod _ fun j _ =>
      (Normal.continuous_pdf_right _ _).measurable.comp
        ((measurable_pi_apply j).comp measurable_snd)
  rw [fresh_eq, ← withDensity_mul _ hm.ennreal_ofReal
    (continuous_density G).measurable.ennreal_ofReal, G.pool_eq]
  congr 1
  funext x
  simp only [Pi.mul_apply, density, likelihood, prod_div_distrib]
  have hp : 0 < ∏ j, Normal.pdf G.β 0 (x.2 j) := prod_pos fun _ _ => Normal.pdf_pos G.pos _ _
  rw [← ENNReal.ofReal_mul hp.le, mul_left_comm, mul_div_cancel₀ _ hp.ne']
  rfl

omit [DecidableEq V] [DecidableEq E] in
theorem law_eq (G : Graph N V E) (m : ℕ) (Δ : ℝ) :
    G.law m Δ = (freshWorld G m Δ).withDensity (fun x => ENNReal.ofReal (density G x.1)) := by
  rw [Graph.law, pool_eq, prod_withDensity_left (continuous_density G).measurable.ennreal_ofReal]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
