module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Response

/-! All separated tuples of later marks in a set of good sites. Each tuple is
bounded by its weak-leg price, and the prices of all tuples are summed with the
number of sites for every free coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- All separated tuples of later marks in a set of good sites, for one terminal vertex. -/
theorem separated_sum (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) (hm : Odd (m+2)) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ)
      {A : Finset ↥Λ} {t u : ↥Λ} {f : Site → Site} {ℓ j : ℕ} {wt : ↥Λ → ℝ} {ω : ℝ},
      0 ≤ r → r ≤ 1 → 4 * 2^j ≤ ℓ →
      (∀ x ∈ A, f x.val ∈ Λ ∧ ‖f x.val - x.val‖ = (2:ℝ)^j ∧
        axial ν (2^j) / 4 ≤ response (freeGraph betaChi_pos.le Λ) r x (retract h0 (f x.val))) →
      (∀ x, 0 ≤ wt x) → (∀ x ∈ A, wt x ≤ ω) →
      ∑ s ∈ (Finset.univ : Finset (Fin (m+2) → ↥A)).filter (fun s =>
          Spaced (List.ofFn fun k => (s k).val.val) t.val (D*ℓ) ℓ),
        (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law (freeGraph betaChi_pos.le Λ) r u t ≤
        ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) *
          ∑ s : Fin (m+2) → ↥A, weakPrice (state r h0) f (List.ofFn fun k => (s k).val.val) u.val
            (Real.sqrt (r u)) (padUnit ν ρ j C) := by
  obtain ⟨D,C,hD,hC,ht⟩ := tuple_bound hν hρ hρ' (m+2)
  refine ⟨D,C,hD,hC,?_⟩
  intro Λ r h0 A t u f ℓ j wt ω hr0 hr1 hj hA hw hω
  have hU := Threshold.axial_pos hν (2^j)
  have hV : 0 ≤ padUnit ν ρ j C := (div_pos (mul_pos (mul_pos hC
    (Threshold.boxDensity_pos hν (by positivity))) (NearLeg.width_pos hν ρ j)) hU).le
  have hT : 0 ≤ tupleCost ν ρ (m+2) ℓ j C := by
    have hW : 0 ≤ 72 * Qualification.amplitude ν (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have := Threshold.axial_nonneg hν ℓ
    have := Threshold.axial_nonneg hν (2^j)
    have := (NearLeg.width_pos hν ρ j).le
    have : 0 ≤ Threshold.boxDensity ν ℓ := by
      unfold Threshold.boxDensity
      exact div_nonneg (Threshold.boxSum_pos hν ℓ).le (by positivity)
    unfold tupleCost
    positivity
  have hκ : 0 ≤ 4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C := by positivity
  have hω0 : 0 ≤ ω ∨ A = ∅ := by
    by_cases he : A = ∅
    · exact .inr he
    · obtain ⟨x,hx⟩ := Finset.nonempty_of_ne_empty he
      exact .inl ((hw x).trans (hω x hx))
  have hP (s : Fin (m+2) → ↥A) : 0 ≤ weakPrice (state r h0) f (List.ofFn fun k => (s k).val.val)
      u.val (Real.sqrt (r u)) (padUnit ν ρ j C) := weakPrice_nonneg (Real.sqrt_nonneg _) hV
  have hstep (s : Fin (m+2) → ↥A)
      (hs : Spaced (List.ofFn fun k => (s k).val.val) t.val (D*ℓ) ℓ) :
      (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law (freeGraph betaChi_pos.le Λ) r u t ≤
        ω^(m+2) * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) *
          weakPrice (state r h0) f (List.ofFn fun k => (s k).val.val) u.val
            (Real.sqrt (r u)) (padUnit ν ρ j C) := by
    have hmem (z : ↥Λ) (hz : z ∈ List.ofFn fun k => (s k).val) : ∃ x ∈ A, x = z := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨(s k).val,(s k).property,rfl⟩
    have hmap : (List.ofFn fun k => (s k).val).map Subtype.val = List.ofFn fun k => (s k).val.val := by
      rw [List.map_ofFn]; rfl
    have hi := ht h0 (w := List.ofFn fun k => (s k).val) (t := t) (u := u) (f := f) (ℓ := ℓ) (j := j)
      hr0 hr1 (List.length_ofFn) hm (by rwa [hmap]) hj
      (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := hmem z hz
        exact ⟨(hA x hx).1,(hA x hx).2.1⟩)
      (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := hmem z hz
        obtain ⟨h1,h2,h3⟩ := hA x hx
        have hv : (retract h0 (f x.val)).val = f x.val := retract_val h0 h1
        have hn : (((2^j:ℕ)):ℝ) ≤ ‖x.val - (retract h0 (f x.val)).val‖ := by
          rw [hv,norm_sub_rev,h2]; push_cast; rfl
        have := (radius_of_pad hν hr1 h0 hn h3).2.2
        rw [hv] at this
        exact this)
    rw [hmap] at hi
    have hprod : (∏ k, wt (s k).val) ≤ ω^(m+2) := by
      calc (∏ k, wt (s k).val) ≤ ∏ _k : Fin (m+2), ω :=
            Finset.prod_le_prod₀ (fun k _ => hw _) (fun k _ => hω _ (s k).property)
        _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hint : 0 ≤ ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
        ∂Marked.law (freeGraph betaChi_pos.le Λ) r u t :=
      integral_nonneg fun h => lapse_product_nonneg r _ h
    rw [mul_assoc]
    exact mul_le_mul hprod hi hint ((Finset.prod_nonneg fun k _ => hw _).trans hprod)
  refine (Finset.sum_le_sum fun s hs => hstep s (Finset.mem_filter.mp hs).2).trans ?_
  rw [← Finset.mul_sum]
  rcases hω0 with hω0 | he
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hω0 _) hκ)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => hP s
  · subst he
    have : IsEmpty (Fin (m+2) → ↥(∅ : Finset ↥Λ)) := by
      refine ⟨fun s => ?_⟩
      exact absurd (s 0).property (Finset.notMem_empty _)
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
