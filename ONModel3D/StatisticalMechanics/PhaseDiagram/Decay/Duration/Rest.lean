module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shift
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate

/-! The table left after the extraction of the outer labels, summable/duration.md (5).
The `2 l` double labels sit at independent positions, some of their legs are missing,
and every missing leg pays the square root of the distance scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {l : ℕ}

/-- Positions of the positive and of the negative double labels. -/
abbrev Atom (l : ℕ) := Fin l ⊕ Fin l

/-- The legs of `l` double labels. -/
abbrev Leg (l : ℕ) := Fin l × Fin 2

/-- The number of remaining legs at each position. -/
def degree (S T : Finset (Leg l)) : Atom l → ℕ :=
  Sum.elim (fun a => (S.filter fun s => s.1 = a).card) (fun a => (T.filter fun t => t.1 = a).card)

/-- The table of the remaining legs. -/
def rest (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (S T : Finset (Leg l))
    (p : Atom l → Site) : ℝ :=
  windowed i j ν (S.val.map fun s => unit (p (.inl s.1))) (T.val.map fun t => unit (p (.inr t.1)))

/-- The factor of one position. -/
def factor (i j : Fin N) (S T : Finset (Leg l)) (a : Atom l) (s : Spin N) : ℂ :=
  Sum.elim (fun _ => coord i j s) (fun _ => starRingEnd ℂ (coord i j s)) a ^ degree S T a

theorem spread_rest (S T : Finset (Leg l)) (p : Atom l → Site) (σ : SpinConfiguration N) :
    spread i j (S.val.map fun s => unit (p (.inl s.1))) (T.val.map fun t => unit (p (.inr t.1))) σ =
      ∏ a, factor i j S T a (σ (p a)) := by
  simp only [spread, Multiset.map_map, Function.comp_def, window_unit, Fintype.prod_sum_type,
    factor, degree, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact (Finset.prod_comp (s := S) (fun a => coord i j (σ (p (.inl a)))) Prod.fst).trans
      (Finset.prod_subset (Finset.subset_univ _) fun a _ ha => by
        rw [Finset.card_eq_zero.mpr, pow_zero]
        exact Finset.filter_eq_empty_iff.mpr fun s hs he =>
          ha (Finset.mem_image.mpr ⟨s, hs, he⟩))
  · exact (Finset.prod_comp (s := T) (fun a => starRingEnd ℂ (coord i j (σ (p (.inr a)))))
      Prod.fst).trans (Finset.prod_subset (Finset.subset_univ _) fun a _ ha => by
        rw [Finset.card_eq_zero.mpr, pow_zero]
        exact Finset.filter_eq_empty_iff.mpr fun s hs he =>
          ha (Finset.mem_image.mpr ⟨s, hs, he⟩))

theorem continuous_factor (S T : Finset (Leg l)) (a : Atom l) : Continuous (factor i j S T a) := by
  unfold factor
  rcases a with a | a
  · exact (continuous_coord i j).pow _
  · exact (Complex.continuous_conj.comp (continuous_coord i j)).pow _

theorem norm_sum_factor (S T : Finset (Leg l)) (a : Atom l) (Q : Finset Site)
    (σ : SpinConfiguration N) :
    ‖∑ x ∈ Q, factor i j S T a (σ x)‖ = ‖∑ x ∈ Q, coord i j (σ x) ^ degree S T a‖ := by
  rcases a with a | a
  · rfl
  · rw [← Complex.norm_conj (∑ x ∈ Q, coord i j (σ x) ^ _), map_sum]
    simp only [factor, Sum.elim_inr, map_pow]

theorem rest_shift (ht : IsTranslationInvariant ν) (S T : Finset (Leg l)) (w : Site)
    (p : Atom l → Site) : rest i j ν S T (fun a => p a + w) = rest i j ν S T p := by
  have hc (q : Atom l → Site) :
      Continuous fun σ : SpinConfiguration N => ∏ a, factor i j S T a (σ (q a)) :=
    continuous_finsetProd _ fun a _ => (continuous_factor S T a).comp (continuous_apply _)
  have hi (q : Atom l → Site) :
      Integrable (fun σ : SpinConfiguration N => ∏ a, factor i j S T a (σ (q a))) ν.toMeasure :=
    (hc q).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (q : Atom l → Site) : rest i j ν S T q =
      ∫ σ, (∏ a, factor i j S T a (σ (q a))).re ∂ν.toMeasure := by
    simp only [rest, windowed, spread_rest]
    exact (integral_re (hi q)).symm
  rw [he, he, ← Stiffness.Stem.integral_shift ht w (F := fun σ =>
    (∏ a, factor i j S T a (σ (p a))).re) (Complex.continuous_re.comp (hc p)).measurable]
  simp only [shift, add_comm w]

/-- The average over all positions, with a weight on one of them. -/
theorem rest_average (hpos : ∀ P M : Multiset Window, (∀ v ∈ P, 0 ≤ v) → (∀ v ∈ M, 0 ≤ v) →
      0 ≤ windowed i j ν P M) (ht : IsTranslationInvariant ν) (S T : Finset (Leg l))
    {I V Q : Finset Site} (hQ : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q) (c : Atom l) {φ : Site → ℝ}
    (hφ : ∀ x ∈ I, 0 ≤ φ x) {X : ℕ → ℝ} (hX : ∀ a, 0 < X (degree S T a))
    (h : ∀ a, ∫ σ, ‖∑ x ∈ Q, coord i j (σ x) ^ degree S T a‖ ^ (2 * l) ∂ν.toMeasure ≤
      X (degree S T a) ^ (2 * l)) :
    (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I), φ (p c) * rest i j ν S T p ≤
      (∑ y ∈ I, φ y) * ∏ a, X (degree S T a) := by
  classical
  have hu (x : Site) : (0 : Window) ≤ unit x := Finsupp.single_nonneg.mpr zero_le_one
  have h0 (p : Atom l → Site) : 0 ≤ rest i j ν S T p := by
    refine hpos _ _ ?_ ?_ <;>
      exact fun v hv => by obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hv; exact hu _
  refine (average_le h0 (rest_shift ht S T) hQ c hφ).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg hφ))
  have hcard : Fintype.card (Atom l) = 2 * l := by simp [two_mul]
  have hc (a : Atom l) :
      Continuous fun σ : SpinConfiguration N => ∑ x ∈ Q, factor i j S T a (σ x) :=
    continuous_finsetSum _ fun x _ => (continuous_factor S T a).comp (continuous_apply x)
  have hd (p : Atom l → Site) :
      Continuous fun σ : SpinConfiguration N => ∏ a, factor i j S T a (σ (p a)) :=
    continuous_finsetProd _ fun a _ => (continuous_factor S T a).comp (continuous_apply _)
  have hi (p : Atom l → Site) :
      Integrable (fun σ : SpinConfiguration N => ∏ a, factor i j S T a (σ (p a))) ν.toMeasure :=
    (hd p).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : ∑ p ∈ Fintype.piFinset (fun _ : Atom l => Q), rest i j ν S T p =
      (∫ σ, ∏ a, ∑ x ∈ Q, factor i j S T a (σ x) ∂ν.toMeasure).re := by
    simp only [rest, windowed, spread_rest, Finset.prod_univ_sum]
    rw [integral_finsetSum _ fun p _ => hi p, Complex.re_sum]
  rw [he]
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_prod]
  have : Nonempty (Atom l) := ⟨c⟩
  refine integral_prod_le (fun _ _ => norm_nonneg _) hX
    (fun a => ((hc a).norm.pow _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_finsetProd _ fun a _ => (hc a).norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun a => ?_
  simp only [hcard, norm_sum_factor]
  exact h a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
