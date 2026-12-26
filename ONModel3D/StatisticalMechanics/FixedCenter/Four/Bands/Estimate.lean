module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Sign
import Mathlib.Tactic

/-! Compare the nonnegative integrals before passing to the
ordinary real-valued expectations. No integrability of the
small-radius test is assumed. -/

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

theorem estimate (hv : Resample.Valid G t m Δ C R) (hf : Measurable f) (hr : Measurable r)
    (hF : Measurable F) (hH : Measurable H) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hs : Shift G t Δ C K R f r F H h P A)
    {y δ : ℝ} (hy : 0 < y) (hy' : y ≤ h^2) (hδ : 65536*h^2 ≤ δ) (hδ' : δ ≤ 65537*h^2) :
    (∫⁻ x in {x | r x ^ 2 ≤ y}, ENNReal.ofReal (F x) ∂(Resample.law G t m Δ C K R).map f) ≤
      ENNReal.ofReal (2*P*A) * ∫⁻ x in {x | δ ≤ r x ^ 2 ∧ r x ^ 2 ≤ δ + y},
        ENNReal.ofReal (H x) ∂(Resample.law G t m Δ C K R).map f := by
  let S := {x | r x ^ 2 ≤ y}
  let U := {x | δ ≤ r x ^ 2 ∧ r x ^ 2 ≤ δ + y}
  have hS : MeasurableSet S := measurableSet_le (hr.pow_const _) measurable_const
  have hU : MeasurableSet U := (measurableSet_le measurable_const (hr.pow_const _)).inter
    (measurableSet_le (hr.pow_const _) measurable_const)
  have h₁ := hF.ennreal_ofReal.indicator hS
  have h₂ := hH.ennreal_ofReal.indicator hU
  rw [← lintegral_indicator hS, ← lintegral_indicator hU, lintegral_map_eq hv K hf h₁,
    lintegral_map_eq hv K hf h₂, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z => ?_
  obtain ⟨T,hm,hd,hp⟩ := hs y hy hy' δ hδ hδ' z
  have hm' := (measurable_weight G t m Δ C K R z).ennreal_ofReal.mul
    (h₂.comp (hf.comp (measurable_output G m z.2)))
  refine sign_le hm' hP hm hd fun p => ?_
  by_cases hw : 0 < weight G t Δ C K R z p
  · by_cases ha : f (output G z.2 p) ∈ S
    · obtain ⟨b,hb,hb',he⟩ := hp p hw ha
      have hu : f (output G z.2 (T b p)) ∈ U := ⟨hb,hb'⟩
      refine ⟨b,?_⟩
      simp only [Set.indicator_of_mem ha, Set.indicator_of_mem hu]
      rw [← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul (weight_nonneg G t hv.size C K R z _),
        ← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal (he.trans_eq (mul_assoc _ _ _))
    exact ⟨true, by rw [Set.indicator_of_notMem ha, mul_zero]; exact zero_le⟩
  exact ⟨true, by rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hw), zero_mul]; exact zero_le⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands
end
