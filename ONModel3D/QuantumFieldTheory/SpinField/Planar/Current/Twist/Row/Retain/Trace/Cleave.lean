module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Owed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Linear

/-! Separate the tuples on the chosen sites. The extra factor
in the comparison of four legs is paid in the price of each tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

open Adaptive (lapse lapse_product_nonneg tupleCost padUnit around)
open Long.Cone.Calm (integrable_lapse_prod)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- The tuples of marks on good sites, split into separated tuples and the rest. -/
theorem cleave (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < C → ∀ {S : Arrival} {v : ℕ} {r : S.I → ℝ},
      Indexed S → frame S.o v ⊆ domain S → Comparable ν S v → ∀ {Pool : Set S.I} {A P : Finset S.I} {b u : S.I} {f : Site → Site} {ℓ i : ℕ}
      {w : S.I → ℝ} {ω R x : ℝ}, 0 ≤ x → Priced ν ρ (m+2) D C S v Pool b ℓ i (x/16) → (∀ z ∈ A, z ∈ Pool) →
      0 ≤ r → r ≤ S.q → S.q ≤ 1 → GoodPads ν S v r A f i → 0 < R →
      (∀ x ∈ A, R ≤ around S.graph (ring S i) r x) → A ⊆ P →
      (∀ z ∈ A, z ∈ S.panel v ∧ ring S i z ⊆ S.panel v) → 0 ≤ w →
      0 ≤ ω → (∀ x ∈ A, w x ≤ ω) → (∀ x, x ∉ A → w x = 0) →
      ENNReal.ofReal (∑ t : Fin (m+2) → S.I, (∏ j, w (t j)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law S.graph r u b) ≤
        ENNReal.ofReal (ω^(m+2) * (x * (4^(m+2) / axial ν (2^i) * tupleCost ν ρ (m+2) ℓ i C)) *
            owedBound ν ρ C' S r A u f i (padUnit ν ρ i C) R m) +
          ENNReal.ofReal (ω^(m+2)) * ∑ t ∈ (Fintype.piFinset fun _ : Fin (m+2) => P).filter
            (fun t => ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ),
              ∫⁻ h, ∏ j, ENNReal.ofReal (S.q (t j) - h 0 (t j))
                ∂Marked.law S.graph r u b := by
  obtain ⟨C',hC',howed⟩ := owed hν hρ hρ'
  refine ⟨C',hC',?_⟩
  intro D C hC S v r hi hf hcmp Pool A P b u f ℓ i w ω R x hx hT hPool hr0 hrq hq1 hA hR hring hAP hpanel hw hω hωA hw0
  set G := S.graph
  have hr1 : r ≤ 1 := hrq.trans hq1
  have hfin := Marked.law_finite G u b hr0
  set F : (Fin (m+2) → S.I) → ℝ := fun t => (∏ j, w (t j)) *
    ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b
  have hint (t : Fin (m+2) → S.I) : 0 ≤ ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
      ∂Marked.law G r u b := integral_nonneg fun h => lapse_product_nonneg r _ h
  have hF0 (t : Fin (m+2) → S.I) : 0 ≤ F t := mul_nonneg (Finset.prod_nonneg fun j _ => hw _) (hint t)
  set T := Fintype.piFinset fun _ : Fin (m+2) => A
  have h₁ : ∑ t, F t = ∑ t ∈ T, F t := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun t _ ht => ?_).symm
    rw [Fintype.mem_piFinset] at ht
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) (hw0 _ hj)) _
  rw [h₁,← Finset.sum_filter_add_sum_filter_not T
    (fun t => Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ)]
  refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hS : ∑ t ∈ T.filter (fun t => Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ), F t =
        ∑ s ∈ (Finset.univ : Finset (Fin (m+2) → ↥A)).filter (fun s =>
          Spaced (List.ofFn fun k => (S.loc (s k).val)) (S.loc b) (D*ℓ) ℓ),
          (∏ k, w (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
            ∂Marked.law G r u b := by
      symm
      refine Finset.sum_bij' (fun s _ => fun k => (s k).val)
        (fun t ht => fun k => ⟨t k, Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 k⟩)
        (fun s hs => ?_) (fun t ht => ?_) (fun s _ => rfl) (fun t _ => rfl) (fun s _ => rfl)
      · rw [Finset.mem_filter] at hs ⊢
        exact ⟨Fintype.mem_piFinset.mpr fun k => (s k).property,hs.2⟩
      · rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _,ht.2⟩
    rw [hS]
    refine (separated_sum hν m hC hi hf (A := A) (t := b) (u := u) (f := f) (wt := w) (ω := ω)
      (show 0 ≤ x/16 by positivity) hT hPool hr0 hrq hq1 hA hw hωA).trans ?_
    have hκ : 0 ≤ ω^(m+2) * (x/16 * (4^(m+2) / axial ν (2^i) * tupleCost ν ρ (m+2) ℓ i C)) := by
      refine mul_nonneg (pow_nonneg hω _) (mul_nonneg (by positivity) <| mul_nonneg (div_nonneg (by positivity)
        (Threshold.axial_nonneg hν _)) ?_)
      have := Threshold.axial_nonneg hν ℓ
      have := Threshold.axial_nonneg hν (2^i)
      have := (NearLeg.width_pos hν ρ i).le
      have := (Threshold.boxDensity_pos hν (show 0 < 2^i by positivity)).le
      have : 0 ≤ Threshold.boxDensity ν ℓ := by
        unfold Threshold.boxDensity
        exact div_nonneg (Threshold.boxSum_pos hν ℓ).le (by positivity)
      have : 0 ≤ 72 * Qualification.amplitude ν (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      unfold tupleCost padUnit
      positivity
    have hV : 0 < padUnit ν ρ i C := div_pos (mul_pos (mul_pos hC
      (Threshold.boxDensity_pos hν (by positivity))) (NearLeg.width_pos hν ρ i)) (Threshold.axial_pos hν _)
    refine (mul_le_mul_of_nonneg_left (howed hi hf hcmp (u := u) hr0 hrq hq1 hV hR
      hA hpanel hring m) hκ).trans_eq ?_
    ring
  · rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hF0 t,Finset.mul_sum]
    have hsub : T.filter (fun t => ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ) ⊆
        (Fintype.piFinset fun _ : Fin (m+2) => P).filter
          (fun t => ¬ Spaced (List.ofFn fun j => (S.loc (t j))) (S.loc b) (D*ℓ) ℓ) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Fintype.mem_piFinset.mpr fun k => hAP (Fintype.mem_piFinset.mp ht.1 k),ht.2⟩
    refine (Finset.sum_le_sum fun t ht => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le)
    have hT := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1
    have hp : ∏ j, w (t j) ≤ ω^(m+2) := by
      calc ∏ j, w (t j) ≤ ∏ _j : Fin (m+2), ω :=
            Finset.prod_le_prod₀ (fun j _ => hw _) (fun j _ => hωA _ (hT j))
        _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => hw _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hp) ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_lapse_prod G hr0 hr1 u b _)
      (Filter.Eventually.of_forall fun h => lapse_product_nonneg r _ h)]
    refine lintegral_mono_ae ?_
    filter_upwards [Marked.law_bound G u b hr0] with h hh
    rw [List.map_ofFn,List.prod_ofFn]
    simp only [Function.comp_def]
    rw [ENNReal.ofReal_prod_of_nonneg (f := fun j => lapse r (t j) h) fun j _ => le_max_left _ _]
    refine Finset.prod_le_prod fun j _ => ?_
    unfold lapse
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_max]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hrq _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
