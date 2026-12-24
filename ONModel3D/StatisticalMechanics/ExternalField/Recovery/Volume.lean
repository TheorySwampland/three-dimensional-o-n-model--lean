module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignTest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
public import Mathlib.Analysis.Convex.Integral

/-! A volume term bounded by the surface of every cube is nonpositive.
Heights of a stationary law add up to the volume times its mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem nonpos_of_surface {c C : ℝ}
    (h : ∀ r : ℕ, c * (box (r+1)).card ≤ C * ((box (r+1) \ box r).card : ℝ)) : c ≤ 0 := by
  let P := XY.Current.packing ({0} : Finset Site)
  have hlim := P.ratio.const_mul C
  rw [mul_zero] at hlim
  by_contra! hc
  refine hc.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_))
  obtain ⟨r,hi,ho⟩ := P.cubes n
  have hn : (0 : ℝ) < P.count n := Nat.cast_pos.mpr (P.positive n)
  have hcard : P.count n ≤ (P.outer n).card := by
    have he := Finset.card_le_card_of_injOn (s := Finset.univ) (P.shift n)
      (fun i _ => P.inner_subset n (P.window_subset n i (by
        simpa only [add_zero] using
          (mem_move (P.shift n i) 0).mpr (Finset.mem_singleton_self (0 : Site)))))
      (P.injective n).injOn
    simpa only [Finset.card_univ,Fintype.card_fin] using he
  have hr := h r
  rw [← hi,← ho] at hr
  rw [← mul_div_assoc,le_div_iff₀ hn]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hc.le).trans hr

theorem integral_height (ht : IsTranslationInvariant μ) (u : Spin N) (Λ : Finset Site) :
    (∫ σ, ∑ x ∈ Λ, ⟪u.val,(σ x).val⟫_ℝ ∂μ.toMeasure) =
      Λ.card * ⟪u.val,magnetization μ⟫_ℝ := by
  have he := Sign.readings_heightSum (S := Λ) μ u
  simp only [(translationInvariant_iff _).mp ht,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul] at he
  rw [← he]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  exact (Finset.sum_coe_sort Λ fun x => ⟪u.val,(σ x).val⟫_ℝ).symm

theorem continuous_height_sum (u : Spin N) (Λ : Finset Site) :
    Continuous fun σ : SpinConfiguration N => ∑ x ∈ Λ, ⟪u.val,(σ x).val⟫_ℝ :=
  continuous_finsetSum _ fun x _ => continuous_const.inner (continuous_spin N x)

/-- Jensen's inequality for the exponential of a continuous function. -/
theorem exp_integral_le (μ : ProbabilityMeasure (SpinConfiguration N))
    {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
    Real.exp (∫ σ, f σ ∂μ.toMeasure) ≤ ∫ σ, Real.exp (f σ) ∂μ.toMeasure :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
