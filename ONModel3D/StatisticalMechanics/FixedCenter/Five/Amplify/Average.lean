module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Path

/-! Averaging the angular comparison in an ordered plan. This operation
only integrates observables of the segment with its actual exceptional
set. No choice of tangent field across interpolation times is involved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Transport (point continuous_point)
open Heat (truncated regular_truncated deriv_truncated_eq)
open Moderate.Exchange (tableGain continuous_tableGain)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D b h M L η : ℝ} {d : V → ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} [IsProbabilityMeasure π]

theorem integrable_via (hn : Network u v J D) (t : E → ℝ) (b : ℝ) (hh : 0 < h)
    (hz : ∀ᵐ z ∂π, z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (r s : ℝ) :
    IntegrableOn (fun a => ∫ z, via u v J t b d h (truncated h) a z ∂π) (Set.Icc r s) :=
  (integrable_via_joint hn t b h (regular_truncated hh).toSmooth hz r s).integral_prod_right

theorem price_map (hn : Network u v J D) (t : E → ℝ) (d : V → ℝ) (L s : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) :
    (∫ w, price u v J t d L w ∂π.map (point s)) =
      ∫ z, price u v J t d L (point s z) ∂π :=
  integral_map (continuous_point s).measurable.aemeasurable
    (continuous_price hn t d L).aestronglyMeasurable

theorem integrable_price_map (hn : Network u v J D) (t : E → ℝ) (L : ℝ)
    (hz : ∀ᵐ z ∂π, z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (r s : ℝ) :
    IntegrableOn (fun a => ∫ w, price u v J t d L w ∂π.map (point a)) (Set.Icc r s) := by
  simp_rw [price_map hn t d L]
  exact (integrable_price_joint hn t L hz r s).integral_prod_right

/-- The endpoint contribution is explicit for any width η between zero and
one half. The softened error only involves the price in the unmarked law. -/
theorem transfer_mean (hn : Network u v J D) (hd : Split.Box d) (ht : ∀ e, |t e| ≤ 1/2)
    (hb : 0 < b) (hh : 0 < h) (hh' : h ≤ b) (hM : 0 < M) (hL : 0 ≤ L)
    (hz : ∀ᵐ z ∂π, z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hη : η ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ z, tableGain u v J t z.1 ∂π) ≤
      (∫ z, tableGain u v J t (raised (bad h z) d z.2) ∂π) +
      D ^ 2 / 2 * (∫ z, ((bad h z).card : ℝ) ∂π) + 2 * η * endpoint D * Fintype.card V +
      (∫ s in Set.Icc η (1-η), ∫ z, via u v J t b d h (truncated h) s z ∂π) +
      M⁻¹ * ((∫ s in Set.Icc η (1-η),
        ∫ w, price u v J (fun e => 2*t e) d L w ∂π.map (point s)) +
        L * (∫ z, ((bad h z).card : ℝ) ∂π)) +
      (M⁻¹ * Angular.price D (2*M)) * (∫ z, edge b d z ∂π) := by
  let U := Set.Icc η (1-η)
  let y := fun e => 2 * t e
  let R := 2 * η * endpoint D * Fintype.card V
  let T := M⁻¹ * Angular.price D (2*M)
  have hx : Integrable (fun z => tableGain u v J t z.1) π :=
    Angular.integrable_box measurable_fst.aestronglyMeasurable
      (hz.mono fun z h => ⟨h.1.1, h.1.2.trans hd.small⟩) (continuous_tableGain hn.strength _)
  have hy := integrable_raised_gain hn t hz h
  have hc : Integrable (fun z => ((bad h z).card : ℝ)) π := integrable_card (measurable_bad h)
  have he : Integrable (edge b d) π := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Set.Icc 0 d ×ˢ Set.Icc 0 d) (continuous_edge b d).continuousOn
    exact Integrable.of_bound (continuous_edge b d).aestronglyMeasurable C (hz.mono hC)
  have hv := integrable_via_joint hn t b h (regular_truncated hh).toSmooth hz η (1-η)
  have hp := integrable_price_joint hn y L hz η (1-η)
  have hi : Integrable (fun z => ∫ s in U, via u v J t b d h (truncated h) s z) π :=
    hv.integral_prod_left
  have hj : Integrable (fun z => ∫ s in U, price u v J y d L (point s z)) π :=
    hp.integral_prod_left

  have h1 := hy.add (hc.const_mul (D^2 / 2))
  have h2 := h1.add (integrable_const R)
  have h3 := h2.add hi
  have h4 := hj.add (hc.const_mul L)
  have h5 := h3.add (h4.const_mul M⁻¹)
  have hflat : ∀ a ∈ Set.Icc 0 h, deriv (truncated h) a = a := by
    intro a ha
    exact deriv_truncated_eq hh (by rw [abs_of_nonneg ha.1]; exact ha.2)
  refine (integral_mono_ae hx (h5.add (he.const_mul T)) ?_).trans_eq ?_
  · filter_upwards [hz, ho] with z hw hzw
    exact transfer hn hd ht hb hh' hflat hM hL hw hzw hη
  · simp_rw [price_map hn _ d L]
    simp only [Pi.add_apply]
    erw [integral_add h5 (he.const_mul _), integral_add h3 (h4.const_mul _), integral_add h2 hi,
      integral_add h1 (integrable_const _), integral_add hy (hc.const_mul _),
      integral_const_mul M⁻¹, integral_add hj (hc.const_mul _), integral_const_mul L,
      integral_const_mul (D^2 / 2), integral_const_mul T, integral_const, probReal_univ, one_smul,
      integral_integral_swap hv, integral_integral_swap hp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
