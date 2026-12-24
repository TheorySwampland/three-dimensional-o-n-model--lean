module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Owed

/-! The tuples of marks on good sites, for one terminal vertex. A separated tuple
is exchanged at the weak leg and paid by the responses of the residual graph. A
tuple which is not separated is bounded by the clocks of the whole path, since the
continuation only lowers the radii further. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Adaptive Relative.Weak Relative
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The responses which pay the separated tuples of a set of good sites. -/
def owedBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ C : ℝ) {Λ : Finset Site}
    (r : ↥Λ → ℝ) (h0 : (0:Site) ∈ Λ) (A : Finset ↥Λ) (u : ↥Λ) (f : Site → Site) (i : ℕ)
    (V R : ℝ) (m : ℕ) : ℝ :=
  ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * (4 * ∑ x ∈ A, response (freeGraph betaChi_pos.le Λ) r u x) +
    V⁻¹ * ((((m:ℝ)+2) * (A.card:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m) *
        ∑ x ∈ A, nearPrice ν ρ C r u i R x +
      ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * (64 * ∑ x ∈ A, ∑ y ∈ A,
        pairResponse (freeGraph betaChi_pos.le Λ) r u (retract h0 (f y.val)) x))

open scoped Classical in
/-- The tuples of marks on good sites, split into separated tuples and the rest. -/
theorem cleave (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {D : ℕ} {C : ℝ}, 0 < C → ∀ {Λ : Finset Site} {q r : ↥Λ → ℝ}
      (h0 : (0:Site) ∈ Λ) {Pool : Set ↥Λ} {A P : Finset ↥Λ} {b u : ↥Λ} {f : Site → Site} {ℓ i : ℕ}
      {w : ↥Λ → ℝ} {ω R x : ℝ}, 0 ≤ x → Priced ν ρ (m+2) D C h0 q Pool b ℓ i x → (∀ z ∈ A, z ∈ Pool) →
      0 ≤ r → r ≤ q → q ≤ 1 → GoodPads ν r h0 A f i → 0 < R →
      (∀ x ∈ A, R ≤ around (freeGraph betaChi_pos.le Λ) (ring Λ i) r x) → A ⊆ P → 0 ≤ w →
      0 ≤ ω → (∀ x ∈ A, w x ≤ ω) → (∀ x, x ∉ A → w x = 0) →
      ENNReal.ofReal (∑ t : Fin (m+2) → ↥Λ, (∏ j, w (t j)) *
          ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
            ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b) ≤
        ENNReal.ofReal (ω^(m+2) * (x * (4^(m+2) / axial ν (2^i) * tupleCost ν ρ (m+2) ℓ i C)) *
            owedBound ν ρ C' r h0 A u f i (padUnit ν ρ i C) R m) +
          ENNReal.ofReal (ω^(m+2)) * ∑ t ∈ (Fintype.piFinset fun _ : Fin (m+2) => P).filter
            (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ),
              ∫⁻ h, ∏ j, ENNReal.ofReal (q (t j) - h 0 (t j))
                ∂Marked.law (freeGraph betaChi_pos.le Λ) r u b := by
  obtain ⟨C',hC',howed⟩ := owed hν hρ hρ'
  refine ⟨C',hC',?_⟩
  intro D C hC Λ q r h0 Pool A P b u f ℓ i w ω R x hx hT hPool hr0 hrq hq1 hA hR hring hAP hw hω hωA hw0
  set G := freeGraph betaChi_pos.le Λ
  have hr1 : r ≤ 1 := hrq.trans hq1
  have hfin := Marked.law_finite G u b hr0
  set F : (Fin (m+2) → ↥Λ) → ℝ := fun t => (∏ j, w (t j)) *
    ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod ∂Marked.law G r u b
  have hint (t : Fin (m+2) → ↥Λ) : 0 ≤ ∫ h, ((List.ofFn t).map fun x => lapse r x h).prod
      ∂Marked.law G r u b := integral_nonneg fun h => lapse_product_nonneg r _ h
  have hF0 (t : Fin (m+2) → ↥Λ) : 0 ≤ F t := mul_nonneg (Finset.prod_nonneg fun j _ => hw _) (hint t)
  set T := Fintype.piFinset fun _ : Fin (m+2) => A
  have h₁ : ∑ t, F t = ∑ t ∈ T, F t := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun t _ ht => ?_).symm
    rw [Fintype.mem_piFinset] at ht
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) (hw0 _ hj)) _
  rw [h₁,← Finset.sum_filter_add_sum_filter_not T
    (fun t => Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ)]
  refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    have hS : ∑ t ∈ T.filter (fun t => Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ), F t =
        ∑ s ∈ (Finset.univ : Finset (Fin (m+2) → ↥A)).filter (fun s =>
          Spaced (List.ofFn fun k => (s k).val.val) b.val (D*ℓ) ℓ),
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
    refine (separated_sum hν m hC h0 (A := A) (t := b) (u := u) (f := f) (wt := w) (ω := ω)
      hx hT hPool hr0 hrq hq1 hA hw hωA).trans ?_
    have hκ : 0 ≤ ω^(m+2) * (x * (4^(m+2) / axial ν (2^i) * tupleCost ν ρ (m+2) ℓ i C)) := by
      refine mul_nonneg (pow_nonneg hω _) (mul_nonneg hx <| mul_nonneg (div_nonneg (by positivity)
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
    exact mul_le_mul_of_nonneg_left (howed h0 hr0 hr1 hV hR hA hring m) hκ
  · rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hF0 t,Finset.mul_sum]
    have hsub : T.filter (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ) ⊆
        (Fintype.piFinset fun _ : Fin (m+2) => P).filter
          (fun t => ¬ Spaced (List.ofFn fun j => (t j).val) b.val (D*ℓ) ℓ) := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
