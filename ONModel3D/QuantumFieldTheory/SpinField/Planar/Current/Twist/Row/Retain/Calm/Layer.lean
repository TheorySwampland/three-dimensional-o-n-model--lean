module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Separate

/-! Summation of the separated labelled tuples of an arrival graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Adaptive (tupleCost padUnit weakPrice weakPrice_nonneg lapse lapse_product_nonneg)
open Relative.Weak (Spaced)
open Relative.Probe (frame)
open Threshold (axial)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- All separated tuples of later marks in a set of good sites, for one terminal vertex. -/
theorem separated_sum (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (m : ℕ) {D : ℕ} {C : ℝ}
    (hC : 0 < C) {S : Arrival} {v : ℕ} {r : S.I → ℝ} (hi : Indexed S)
    (hf : frame S.o v ⊆ domain S) {Pool : Set S.I}
      {A : Finset S.I} {t u : S.I} {f : Site → Site} {ℓ j : ℕ} {wt : S.I → ℝ} {ω x : ℝ} (hx : 0 ≤ x)
      (ht : Priced ν ρ (m+2) D C S v Pool t ℓ j x) (hAP : ∀ z ∈ A, z ∈ Pool) :
      0 ≤ r → r ≤ S.q → S.q ≤ 1 →
      GoodPads ν S v r A f j →
      (∀ x, 0 ≤ wt x) → (∀ x ∈ A, wt x ≤ ω) →
      ∑ s ∈ (Finset.univ : Finset (Fin (m+2) → ↥A)).filter (fun s =>
          Spaced (List.ofFn fun k => S.loc (s k).val) (S.loc t) (D*ℓ) ℓ),
        (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law S.graph r u t ≤
        ω^(m+2) * (x * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C)) *
          ∑ s : Fin (m+2) → ↥A, weakPrice (state S r) f (List.ofFn fun k => S.loc (s k).val) (S.loc u)
            (Real.sqrt (r u)) (padUnit ν ρ j C) := by
  intro hr0 hrq hq hA hw hω
  have hr1 := hrq.trans hq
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
  have hκ : 0 ≤ x * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C) := by positivity
  have hω0 : 0 ≤ ω ∨ A = ∅ := by
    by_cases he : A = ∅
    · exact .inr he
    · obtain ⟨x,hx⟩ := Finset.nonempty_of_ne_empty he
      exact .inl ((hw x).trans (hω x hx))
  have hP (s : Fin (m+2) → ↥A) : 0 ≤ weakPrice (state S r) f (List.ofFn fun k => S.loc (s k).val)
      (S.loc u) (Real.sqrt (r u)) (padUnit ν ρ j C) := weakPrice_nonneg (Real.sqrt_nonneg _) hV
  have hstep (s : Fin (m+2) → ↥A)
      (hs : Spaced (List.ofFn fun k => S.loc (s k).val) (S.loc t) (D*ℓ) ℓ) :
      (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law S.graph r u t ≤
        ω^(m+2) * (x * (4^(m+2) / axial ν (2^j) * tupleCost ν ρ (m+2) ℓ j C)) *
          weakPrice (state S r) f (List.ofFn fun k => S.loc (s k).val) (S.loc u)
            (Real.sqrt (r u)) (padUnit ν ρ j C) := by
    have hmem (z : S.I) (hz : z ∈ List.ofFn fun k => (s k).val) : ∃ x ∈ A, x = z := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨(s k).val,(s k).property,rfl⟩
    have hmap : (List.ofFn fun k => (s k).val).map S.loc = List.ofFn fun k => S.loc (s k).val := by
      rw [List.map_ofFn]; rfl
    have hi := ht (w := List.ofFn fun k => (s k).val) (u := u) (f := f) hr0 hrq (List.length_ofFn)
      (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := hmem z hz
        exact hAP x hx) (by rwa [hmap])
      (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := hmem z hz
        exact ⟨(hA x hx).1,(hA x hx).2.1⟩)
      (fun z hz => by
        obtain ⟨x,hx,rfl⟩ := hmem z hz
        obtain ⟨h1,_,h3⟩ := hA x hx
        rw [response_state hi,hi.right (hf h1)] at h3
        refine h3.trans (mul_le_of_le_one_left ((state S r).nonneg _) ?_)
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hr1 x))).trans
          (Real.sqrt_le_one.mpr (hr1 _)))
    rw [hmap] at hi
    have hprod : (∏ k, wt (s k).val) ≤ ω^(m+2) := by
      calc (∏ k, wt (s k).val) ≤ ∏ _k : Fin (m+2), ω :=
            Finset.prod_le_prod₀ (fun k _ => hw _) (fun k _ => hω _ (s k).property)
        _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hint : 0 ≤ ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
        ∂Marked.law S.graph r u t :=
      integral_nonneg fun h => lapse_product_nonneg r _ h
    rw [mul_assoc]
    exact mul_le_mul hprod hi hint ((Finset.prod_nonneg fun k _ => hw _).trans hprod)
  refine (Finset.sum_le_sum fun s hs => hstep s (Finset.mem_filter.mp hs).2).trans ?_
  rw [← Finset.mul_sum]
  rcases hω0 with hω0 | he
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hω0 _) hκ)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => hP s
  · subst he
    have : IsEmpty (Fin (m+2) → ↥(∅ : Finset S.I)) := by
      refine ⟨fun s => ?_⟩
      exact absurd (s 0).property (Finset.notMem_empty _)
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
