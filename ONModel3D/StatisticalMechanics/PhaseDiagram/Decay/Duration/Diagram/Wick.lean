module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Model

/-! From Wick sums at distinct auxiliary sites to the matching polynomial.
The threshold on the auxiliary count depends only on the order and the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter Finset Selector.Circle

variable {ι : Type} [LinearOrder ι] [Fintype ι] {s A : Finset ι}
  {W : ι → ι → ℝ} {H : (ι ×ₗ Bool) → ℝ} {K γ z : ℝ} {d : ℕ}
  {U : Finset ι → ℝ}

def tolerance (n : ℕ) (K : ℝ) : ℝ := accuracy (K ^ 2 * scale n) / (1 + K ^ 2)

theorem tolerance_pos (n : ℕ) (K : ℝ) : 0 < tolerance n K :=
  div_pos (accuracy_pos (by unfold scale; positivity)) (by positivity)

theorem tolerance_eq (n : ℕ) (K : ℝ) :
    tolerance n K + K ^ 2 * tolerance n K = accuracy (K ^ 2 * scale n) := by
  rw [← one_add_mul, tolerance, mul_div_cancel₀ _ (by positivity : 1 + K ^ 2 ≠ 0)]

def Enough (n : ℕ) (K : ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ price (n + n) (K * scale n) ^ (n + n) / d ≤ tolerance n K

theorem eventually_enough (n : ℕ) (K : ℝ) : ∀ᶠ d in atTop, Enough n K d :=
  (eventually_ge_atTop 1).and ((tendsto_const_div_atTop_nhds_zero_nat
    (price (n + n) (K * scale n) ^ (n + n))).eventually_le_const (tolerance_pos _ _))

/-- A partial pairing sum with all the optional auxiliary vertices. -/
def partialSum (W : ι → ι → ℝ) (t : ℝ) (A s D : Finset ι) : ℝ :=
  auxiliary (weights W) t (seats A ∅) (seats s D)

/-- The three low signed terms before the auxiliary count goes to infinity. The residual of
a pair of doubled labels is allowed to depend on both the lattice and the pair. -/
structure Wick (W : ι → ι → ℝ) (s A : Finset ι) (K γ t : ℝ) (U : Finset ι → ℝ) : Prop where
  zero : |U ∅ - partialSum W t A s ∅| ≤ tolerance s.card K
  one : ∀ u ∈ s, |U {u} - γ * partialSum W t A s {u}| ≤ tolerance s.card K
  two : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∃ E : ℝ, |E| ≤ K / 4 ∧
    |U {u, v} - (γ ^ 2 * partialSum W t A s {u, v} +
      E * partialSum W t A (s \ {u, v}) ∅)| ≤ tolerance s.card K

theorem partialSum_close (hs : 1 ≤ s.card)
    (hc : Range (weights W) H (seats s s) (scale s.card) K)
    (hA : Cluster (weights W) H (seats s s) (seats A ∅) d z) (had : A.card = d)
    (hd : Enough s.card K d) {T D : Finset ι} (ht : T ⊆ s) (hD : D ⊆ s) :
    |partialSum W (z / d) A T D - matching (weights W) H (seats T D)| ≤ tolerance s.card K := by
  have hsub : seats T D ⊆ seats s s := by
    intro p hp
    rw [mem_seats] at hp ⊢
    split_ifs at hp ⊢
    · exact hD hp
    · exact ht hp
  have hsize := card_le_card hsub
  have h1 := auxiliary_close hc (scale_one hs) hd.1 hA hsub (by
    rw [card_seats A, card_empty, Nat.add_zero, had]
    omega)
  rw [card_seats s] at h1 hsize
  have hb : 1 ≤ K * scale s.card := by nlinarith [hc.large, scale_one hs]
  refine h1.trans (le_trans ?_ hd.2)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (hb.trans (le_price _ hb)) hsize)
    (Nat.cast_nonneg _)

theorem two_error {P P' Q E Z M : ℝ} {n : ℕ} (hK : 4 ≤ K) (hγ : |γ| ≤ K)
    (hM : 1 ≤ M) (hE : |E| ≤ K / 4) (hP : |P - P'| ≤ tolerance n K)
    (hQ : |Q| ≤ M + tolerance n K)
    (hZ : |Z - (γ ^ 2 * P + E * Q)| ≤ tolerance n K) :
    |Z - γ ^ 2 * P'| ≤ K * M := by
  have h1 := (tolerance_eq n K).le.trans (accuracy_le (by unfold scale; positivity))
  have ht := tolerance_pos n K
  have h2 : tolerance n K ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg K) ht.le]
  have h3 : |γ ^ 2 * (P - P')| ≤ K ^ 2 * tolerance n K := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hγ _) hP (abs_nonneg _) (sq_nonneg _)
  have h4 : |E * Q| ≤ K / 4 * (M + tolerance n K) := by
    rw [abs_mul]
    exact mul_le_mul hE hQ (abs_nonneg _) (by linarith)
  refine (abs_sub_le Z (γ ^ 2 * P + E * Q) _).trans ((add_le_add hZ le_rfl).trans ?_)
  rw [show γ ^ 2 * P + E * Q - γ ^ 2 * P' = γ ^ 2 * (P - P') + E * Q by ring]
  refine (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add h3 h4))).trans ?_
  nlinarith

theorem Wick.model (h : Wick W s A K γ (z / d) U)
    (hs : 1 ≤ s.card) (hk : 4 ≤ K) (hg : |γ| ≤ K)
    (hc : Range (weights W) H (seats s s) (scale s.card) K)
    (hA : Cluster (weights W) H (seats s s) (seats A ∅) d z) (had : A.card = d)
    (hd : Enough s.card K d) : Model (weights W) H s K γ U := by
  have ht := tolerance_pos s.card K
  have he {T D : Finset ι} := partialSum_close hs hc hA had hd (T := T) (D := D)
  refine ⟨hs, hc, hg, ?_, ?_, ?_⟩
  · refine (abs_sub_le _ (partialSum W (z / d) A s ∅) _).trans
      ((add_le_add h.zero (he Subset.rfl (empty_subset _))).trans ?_)
    rw [← tolerance_eq]
    exact add_le_add le_rfl (le_mul_of_one_le_left ht.le (by nlinarith))
  · intro u hu
    refine (abs_sub_le _ (γ * partialSum W (z / d) A s {u}) _).trans ?_
    rw [← mul_sub, abs_mul, ← tolerance_eq]
    refine add_le_add (h.one _ hu) (mul_le_mul (hg.trans ?_)
      (he Subset.rfl (singleton_subset_iff.mpr hu)) (abs_nonneg _) (sq_nonneg _))
    nlinarith
  · intro u hu v hv hne
    obtain ⟨E, hE, hZ⟩ := h.two u hu v hv hne
    have h0 := (hc.product_bounds (seats_subset (empty_subset _))).1
    refine two_error hk hg ((one_le_pow₀ (scale_one hs)).trans h0) hE
      (he Subset.rfl (insert_subset hu (singleton_subset_iff.mpr hv))) ?_ hZ
    have h1 := he (sdiff_subset : s \ {u, v} ⊆ s) (empty_subset _)
    have hsub : seats (s \ {u, v}) ∅ ⊆ seats s s := by
      exact fun p hp => by
        rw [mem_seats, ite_self]
        exact (mem_sdiff.mp (base_mem (seats_subset (empty_subset _) hp))).1
    have h2 := (abs_sub_abs_le_abs_sub _ _).trans h1
    rw [abs_of_pos (hc.positive hsub)] at h2
    linarith [remove_seats hc (scale_one hs) hu hv hne]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
