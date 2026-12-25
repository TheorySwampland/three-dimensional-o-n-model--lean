module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Count

/-! The exponential of the rank integral is at most a product of row weights
over an independent subfamily, positive/rankgraph.md, the position table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position

open MeasureTheory Module
open scoped Finset

variable {ι m : Type} [Fintype ι]


theorem step_integrable (a R : ℝ) (hR : 1 ≤ R) :
    IntervalIntegrable (fun w : ℝ => if a ≤ w then 1/w else 0) volume 1 R := by
  have h : IntervalIntegrable (fun w : ℝ => 1/w) volume 1 R :=
    intervalIntegral.intervalIntegrable_one_div (fun w hw => by
      rw [Set.uIcc_of_le hR] at hw
      exact (lt_of_lt_of_le one_pos hw.1).ne') continuousOn_id
  rw [intervalIntegrable_iff] at h ⊢
  exact MeasureTheory.Integrable.indicator h (s := Set.Ici a) measurableSet_Ici

theorem step_integral_le {a R : ℝ} (hR : 1 ≤ R) (ha : a ≤ R) :
    ∫ w in (1:ℝ)..R, (if a ≤ w then 1/w else 0) ≤ Real.log (R / max 1 a) := by
  have hM : max 1 a ≤ R := max_le hR ha
  have hM0 : 0 < max 1 a := by positivity
  have hs : (fun w : ℝ => if a ≤ w then 1/w else 0) = (Set.Ici a).indicator fun w => 1/w := rfl
  rw [intervalIntegral.integral_of_le hR, hs, setIntegral_indicator measurableSet_Ici,
    ← integral_one_div_of_pos hM0 (hM0.trans_le hM), intervalIntegral.integral_of_le hM,
    ← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (fun w : ℝ => 1/w) (Set.Icc (max 1 a) R) :=
    ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id fun w hw =>
      (hM0.trans_le hw.1).ne')
  refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun w hw => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    exact (one_div_pos.mpr (hM0.trans_le hw.1)).le
  · exact ⟨max_le hw.1.1.le hw.2, hw.1.2⟩

/-- The integral of the rank is paid by independent rows of size at most `R`. -/
theorem exp_energy_le [Fintype m] (ℓ : m → ι → ℤ) (c : m → ℝ) {α R : ℝ} (h0 : 0 ≤ α) (hR : 1 ≤ R)
    (x : ι → ℤ) : ∃ S : Finset m, LinearIndepOn ℝ (linear ℓ) (S : Set m) ∧
      Real.exp (α * energy ℓ c R x) ≤ ∏ k ∈ S, weight α R (value ℓ c x k) := by
  classical
  obtain ⟨S₀, -, hi, hspan⟩ := exists_greedy (linear ℓ) (fun k => |value ℓ c x k|) Finset.univ
  let S := S₀.filter fun k => |value ℓ c x k| ≤ R
  refine ⟨S, hi.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)), ?_⟩
  have hrank : ∀ w ∈ Set.Icc 1 R, (rankAt ℓ c x w : ℝ) / w ≤
      ∑ k ∈ S, if |value ℓ c x k| ≤ w then 1/w else 0 := by
    intro w hw
    have h1 : rankAt ℓ c x w ≤ #(S₀.filter fun k => |value ℓ c x k| ≤ w) := by
      have hsub : Submodule.span ℝ (linear ℓ '' {k | |value ℓ c x k| ≤ w}) ≤ Submodule.span ℝ
          (((S₀.filter fun k => |value ℓ c x k| ≤ w).image (linear ℓ) : Finset (ι → ℝ)) : Set (ι → ℝ)) := by
        refine Submodule.span_le.mpr ?_
        simpa using hspan w
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
    have h2 : S₀.filter (fun k => |value ℓ c x k| ≤ w) = S.filter fun k => |value ℓ c x k| ≤ w := by
      ext k
      simp only [S, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans hw.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h2] at h1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (zero_le_one.trans hw.1)
  have hE : energy ℓ c R x ≤ ∑ k ∈ S, Real.log (R / max 1 |value ℓ c x k|) := by
    calc energy ℓ c R x ≤ ∫ w in (1:ℝ)..R, ∑ k ∈ S, if |value ℓ c x k| ≤ w then 1/w else 0 :=
          intervalIntegral.integral_mono_on hR (rankAt_integrable ℓ c x le_rfl hR)
            (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum S fun k _ => step_integrable |value ℓ c x k| R hR) hrank
      _ = ∑ k ∈ S, ∫ w in (1:ℝ)..R, if |value ℓ c x k| ≤ w then 1/w else 0 :=
          intervalIntegral.integral_finsetSum fun k _ => step_integrable _ _ hR
      _ ≤ _ := Finset.sum_le_sum fun k hk => step_integral_le hR (Finset.mem_filter.mp hk).2
  calc Real.exp (α * energy ℓ c R x)
      ≤ Real.exp (∑ k ∈ S, α * Real.log (R / max 1 |value ℓ c x k|)) := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE h0)
    _ = ∏ k ∈ S, weight α R (value ℓ c x k) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [weight, ite_eq_left (Finset.mem_filter.mp hk).2, Real.rpow_def_of_pos (by positivity), mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position
end
