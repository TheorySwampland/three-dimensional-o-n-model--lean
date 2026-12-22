module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Count

/-! Changing one coefficient at or below the current outer scale
preserves every earlier screen and hence the full incoming weight.
Integrating the new factor gives the exact keep chance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Wave Budget Bridge
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N n : ℕ} {s : Segment}
    {L M : List Segment} {I : Type} {loc : I → Site} {b : I} {w : List I}

theorem old_order (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) :
    ∀ t ∈ L, s.v ≤ t.u ∧ t.u ≤ t.v := by
  intro t ht
  exact ⟨((List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self).1,
    ((hL.valid t (List.mem_append_left _ ht)).lt hk₀ hk).le⟩

theorem prior_update (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hn : n ≤ s.v)
    (ω : Table) (c : Coeff) :
    let E := events loc K A δ k₀ k (L ++ s::M)
    weight r L E b w (Function.update ω n c) = weight r L E b w ω := by
  refine weight_congr fun t ht => ?_
  obtain ⟨P,Q,he⟩ := List.mem_iff_append.mp ht
  have hp : Admissible X η k₀ k J N (P ++ t :: (Q ++ s::M)) := by
    simpa only [he,List.append_assoc,List.cons_append] using hL
  have ho : ∀ u ∈ L, ∀ i, u.u < i → i ≤ u.v → Function.update ω n c i = ω i := by
    intro u hu i hi _
    have h := (old_order hL hk₀ hk u hu).1
    exact Function.update_of_ne (by omega) _ _
  have hpre : P.Sublist L := by rw [he]; exact List.sublist_append_left _ _
  have hend : (P ++ [t]).Sublist L := by
    rw [he,show P ++ t::Q = (P ++ [t]) ++ Q by simp]
    exact List.sublist_append_left _ _
  have hw (R : List Segment) (hr : R.Sublist L) :
      height (Function.update ω n c) δ k₀ k R = height ω δ k₀ k R :=
    height_congr (hL.sublist (hr.trans (List.sublist_append_left _ _))) hk₀
      (fun u hu => ho u (hr.subset hu)) δ
  simp only [events,test,Set.mem_ofPred_eq,value,slope,he,List.append_assoc,List.cons_append,past_eq hp hk₀ hk,
    hw _ hpre,hw _ hend]

theorem measurable_fresh (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment)
    (s : Segment) (ω : Table) (w : List I) (b : I) :
    MeasurableSet (fresh loc K A δ k₀ k l s ω w b) :=
  (measurable_events loc K A δ k₀ k l s b w).preimage
    ((measurable_replaceAt s.v).comp (measurable_const.prodMk measurable_id))

theorem average_factor {S : Set Coeff} (hs : MeasurableSet S) {l : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ 1) :
    (∫⁻ c, retain (ENNReal.ofReal l) (c ∈ S) ∂Normal.law) =
      ENNReal.ofReal l + ENNReal.ofReal (1-l) * Normal.law S := by
  have he (c : Coeff) : retain (ENNReal.ofReal l) (c ∈ S) =
      ENNReal.ofReal l + S.indicator (fun _ => ENNReal.ofReal (1-l)) c := by
    by_cases h : c ∈ S
    · rw [retain_of_mem h,Set.indicator_of_mem h,← ENNReal.ofReal_add hl (sub_nonneg.mpr hu),
        add_sub_cancel,ENNReal.ofReal_one]
    · rw [retain_of_notMem h,Set.indicator_of_notMem h,add_zero]
  simp_rw [he]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_indicator hs,setLIntegral_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
