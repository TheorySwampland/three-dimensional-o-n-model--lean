module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Owed

/-! The separated tuple cost for a set of sites selected at the
first mark. The initial interval belongs to the current graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial boxDensity)
open Qualification (amplitude)
open NearLeg (width)
open scoped ENNReal Classical




open Adaptive (lapse_product_nonneg source_plain lapse odd_lapse spaced_perm weakPrice weakPrice_nonneg weakPrice_perm_le padUnit tupleCost)
def Priced (θ : Length.Band) (ρ : ℝ) (m D : ℕ) (C : ℝ) {Λ : Finset Site}
    (h0 : (0:Site) ∈ Λ) (q : ↥Λ → ℝ) (Pool : Set ↥Λ) (t : ↥Λ) (ℓ j : ℕ) (x : ℝ) : Prop :=
  ∀ {r : ↥Λ → ℝ} {w : List ↥Λ} {u : ↥Λ} {f : Site → Site}, 0 ≤ r → r ≤ q → w.length = m →
    (∀ z ∈ w, z ∈ Pool) → Spaced (w.map Subtype.val) t.val (D*ℓ) ℓ →
    (∀ z ∈ w, f z.val ∈ Λ ∧ ‖f z.val - z.val‖ = (2:ℝ)^j) →
    (∀ z ∈ w, axial (XY.freeState θ) (2^j) / 4 ≤ (Mark.state θ r h0).pair z.val (f z.val)) →
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
      x * (4^m / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ m ℓ j C) *
        weakPrice (Mark.state θ r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C)

/-- A local end has the price one. -/
theorem priced_local {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (m : ℕ) (hm : Odd m) : ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} (h0 : (0:Site) ∈ Λ)
      {q : ↥Λ → ℝ}, q ≤ 1 → ∀ (t : ↥Λ) (ℓ j : ℕ), 4 * 2^j ≤ ℓ →
        Priced θ ρ m D C h0 q Set.univ t ℓ j 1 := by
  obtain ⟨D,C,hD,hC,ht⟩ := tuple_bound hρ hρ' m
  refine ⟨D,C,hD,hC,fun θ _ h0 q hq t ℓ j hj r w u f hr hrq hw _ hs hf hd => ?_⟩
  rw [one_mul]
  exact ht θ h0 hr (hrq.trans hq) hw hm hs hj hf hd

/-- All separated tuples of later marks in a set of good sites, for one terminal vertex. -/
theorem separated_sum (θ : Length.Band) {ρ : ℝ} (m : ℕ) {D : ℕ} {C : ℝ}
    (hC : 0 < C) {Λ : Finset Site} {q r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ) {Pool : Set ↥Λ}
      {A : Finset ↥Λ} {t u : ↥Λ} {f : Site → Site} {ℓ j : ℕ} {wt : ↥Λ → ℝ} {ω x : ℝ} (hx : 0 ≤ x)
      (ht : Priced θ ρ (m+2) D C h0 q Pool t ℓ j x) (hAP : ∀ z ∈ A, z ∈ Pool) :
      0 ≤ r → r ≤ q → q ≤ 1 →
      (∀ x ∈ A, f x.val ∈ Λ ∧ ‖f x.val - x.val‖ = (2:ℝ)^j ∧
        axial (XY.freeState θ) (2^j) / 4 ≤ response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r x (retract h0 (f x.val))) →
      (∀ x, 0 ≤ wt x) → (∀ x ∈ A, wt x ≤ ω) →
      ∑ s ∈ (Finset.univ : Finset (Fin (m+2) → ↥A)).filter (fun s =>
          Spaced (List.ofFn fun k => (s k).val.val) t.val (D*ℓ) ℓ),
        (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
        ω^(m+2) * (x * (4^(m+2) / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ (m+2) ℓ j C)) *
          ∑ s : Fin (m+2) → ↥A, weakPrice (Mark.state θ r h0) f (List.ofFn fun k => (s k).val.val) u.val
            (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := by
  intro hr0 hrq hq hA hw hω
  have hr1 := hrq.trans hq
  have hU := (Length.Return.Active.band θ).axial_pos (2^j)
  have hV : 0 ≤ padUnit (XY.freeState θ) ρ j C := (div_pos (mul_pos (mul_pos hC
    ((Length.Return.Active.band θ).A_pos (by positivity))) ((Length.Return.Active.band θ).width_pos ρ j)) hU).le
  have hT : 0 ≤ tupleCost (XY.freeState θ) ρ (m+2) ℓ j C := by
    have hW : 0 ≤ 72 * Qualification.amplitude (XY.freeState θ) (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have := (Length.Return.Active.band θ).axial_nonneg ℓ
    have := (Length.Return.Active.band θ).axial_nonneg (2^j)
    have := ((Length.Return.Active.band θ).width_pos ρ j).le
    have : 0 ≤ Threshold.boxDensity (XY.freeState θ) ℓ := by
      unfold Threshold.boxDensity
      exact div_nonneg (Length.positive (Length.in_band θ.property) ℓ).le (by positivity)
    unfold tupleCost
    positivity
  have hκ : 0 ≤ x * (4^(m+2) / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ (m+2) ℓ j C) := by positivity
  have hω0 : 0 ≤ ω ∨ A = ∅ := by
    by_cases he : A = ∅
    · exact .inr he
    · obtain ⟨x,hx⟩ := Finset.nonempty_of_ne_empty he
      exact .inl ((hw x).trans (hω x hx))
  have hP (s : Fin (m+2) → ↥A) : 0 ≤ weakPrice (Mark.state θ r h0) f (List.ofFn fun k => (s k).val.val)
      u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := weakPrice_nonneg (Real.sqrt_nonneg _) hV
  have hstep (s : Fin (m+2) → ↥A)
      (hs : Spaced (List.ofFn fun k => (s k).val.val) t.val (D*ℓ) ℓ) :
      (∏ k, wt (s k).val) * ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
          ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
        ω^(m+2) * (x * (4^(m+2) / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ (m+2) ℓ j C)) *
          weakPrice (Mark.state θ r h0) f (List.ofFn fun k => (s k).val.val) u.val
            (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := by
    have hmem (z : ↥Λ) (hz : z ∈ List.ofFn fun k => (s k).val) : ∃ x ∈ A, x = z := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨(s k).val,(s k).property,rfl⟩
    have hmap : (List.ofFn fun k => (s k).val).map Subtype.val = List.ofFn fun k => (s k).val.val := by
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
        obtain ⟨h1,h2,h3⟩ := hA x hx
        have hv : (retract h0 (f x.val)).val = f x.val := retract_val h0 h1
        have hn : (((2^j:ℕ)):ℝ) ≤ ‖x.val - (retract h0 (f x.val)).val‖ := by
          rw [hv,norm_sub_rev,h2]; push_cast; rfl
        have := (radius_of_pad θ hr1 h0 hn h3).2.2
        rw [hv] at this
        exact this)
    rw [hmap] at hi
    have hprod : (∏ k, wt (s k).val) ≤ ω^(m+2) := by
      calc (∏ k, wt (s k).val) ≤ ∏ _k : Fin (m+2), ω :=
            Finset.prod_le_prod₀ (fun k _ => hw _) (fun k _ => hω _ (s k).property)
        _ = ω^(m+2) := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hint : 0 ≤ ∫ h, ((List.ofFn fun k => (s k).val).map fun x => lapse r x h).prod
        ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t :=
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
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
