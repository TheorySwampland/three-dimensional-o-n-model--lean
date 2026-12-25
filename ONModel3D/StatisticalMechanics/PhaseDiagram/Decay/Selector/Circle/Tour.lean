module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Mover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Wick

/-! The masses of the permutations of the double labels, insert/sample.md (2). A permutation
is read cycle by cycle, one bridge for every step, all bridges with one common budget. The
masses do not depend on the colours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge
open MvPolynomial (X C pderiv)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ} {S : Finset ι} {k l : ι}
  {σ τ : Equiv.Perm ι}

/-- The bridges along the permutation `σ` of `S`. In the state `some (z, k)` the present cycle
has reached the label `k` and returns to the site `z`. A closed cycle costs a factor one half. -/
def tour (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (x : ι → I)
    (o : Option (I × ι)) (S : Finset ι) (σ : Equiv.Perm ι) (q : I → ℝ) : ℝ :=
  match o with
  | none => if h : S.Nonempty then
        tour u v hJ i j x (some (x (S.min' h), S.min' h)) (S.erase (S.min' h)) σ q
      else (vacancy (graph u v J hJ) i j q).toReal
  | some (z, k) => if σ k ∈ S then
        ∫ T, left q (tour u v hJ i j x (some (z, σ k)) (S.erase (σ k)) (Equiv.swap k (σ k) * σ)) T
          ∂link u v hJ (x k) (x (σ k))
      else 1 / 2 * ∫ T, left q (tour u v hJ i j x none S σ) T ∂link u v hJ (x k) z
termination_by 2 * S.card + if o.isSome then 1 else 0
decreasing_by
  all_goals simp only [Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true,
    ite_false]
  · have := Finset.card_erase_lt_of_mem (S.min'_mem h)
    omega
  · rename_i hk
    have := Finset.card_erase_lt_of_mem hk
    omega
  · omega

theorem tour_empty (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (σ : Equiv.Perm ι) (q : I → ℝ) :
    tour u v hJ i j x none ∅ σ q = (vacancy (graph u v J hJ) i j q).toReal := by
  rw [tour, dite_eq_right Finset.not_nonempty_empty]

theorem tour_start (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (hS : S.Nonempty) (σ : Equiv.Perm ι)
    (q : I → ℝ) : tour u v hJ i j x none S σ q =
      tour u v hJ i j x (some (x (S.min' hS), S.min' hS)) (S.erase (S.min' hS)) σ q := by
  rw [tour, dite_eq_left hS]

theorem tour_some (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (z : I) (k : ι) (S : Finset ι)
    (σ : Equiv.Perm ι) (q : I → ℝ) : tour u v hJ i j x (some (z, k)) S σ q = if σ k ∈ S then
        ∫ T, left q (tour u v hJ i j x (some (z, σ k)) (S.erase (σ k)) (Equiv.swap k (σ k) * σ)) T
          ∂link u v hJ (x k) (x (σ k))
      else 1 / 2 * ∫ T, left q (tour u v hJ i j x none S σ) T ∂link u v hJ (x k) z := by
  rw [tour]

theorem tour_close [Fintype ι] (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (z : I) (hk : k ∉ S)
    (hτ : τ ∈ movers S) (q : I → ℝ) : tour u v hJ i j x (some (z, k)) S τ q =
      1 / 2 * ∫ T, left q (tour u v hJ i j x none S τ) T ∂link u v hJ (x k) z := by
  rw [tour_some, ite_eq_right (by rwa [mem_movers.mp hτ k hk])]

theorem tour_step [Fintype ι] (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (z : I) (hk : k ∉ S) (hl : l ∈ S)
    (hτ : τ ∈ movers S) (q : I → ℝ) :
    tour u v hJ i j x (some (z, k)) S (Equiv.swap k l * τ) q =
      ∫ T, left q (tour u v hJ i j x (some (z, l)) (S.erase l) τ) T ∂link u v hJ (x k) (x l) := by
  have h1 : (Equiv.swap k l * τ) k = l := by simp [mem_movers.mp hτ k hk]
  rw [tour_some, h1, ite_eq_left hl, ← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem measurable_rest (hJ : ∀ e, 0 ≤ J e) {F : (I → ℝ) → ℝ} (hF : Measurable F) (y z : I) :
    Measurable fun q : I → ℝ => ∫ T, left q F T ∂link u v hJ y z := by
  have hm : Measurable fun p : (I → ℝ) × (I → ℝ) => left p.1 F p.2 := by
    have hS : MeasurableSet {p : (I → ℝ) × (I → ℝ) | p.2 ∈ below p.1} := by
      have he : {p : (I → ℝ) × (I → ℝ) | p.2 ∈ below p.1} =
          ⋂ y : I, {p : (I → ℝ) × (I → ℝ) | p.2 y < p.1 y} := by
        ext p
        simp [below]
      rw [he]
      refine MeasurableSet.iInter fun y => measurableSet_lt ?_ ?_
      · exact (measurable_pi_apply y).comp measurable_snd
      · exact (measurable_pi_apply y).comp measurable_fst
    exact (hF.comp (measurable_fst.sub measurable_snd)).indicator hS
  exact (hm.stronglyMeasurable.integral_prod_right (ν := link u v hJ y z)).measurable

theorem measurable_tour (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (S : Finset ι) :
    (∀ σ, Measurable (tour u v hJ i j x none S σ)) ∧
      ∀ z k σ, Measurable (tour u v hJ i j x (some (z, k)) S σ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h1 (σ : Equiv.Perm ι) : Measurable (tour u v hJ i j x none S σ) := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp only [funext (tour_empty (i := i) (j := j) hJ x σ)]
        exact (measurable_vacancy _ i j).ennreal_toReal
      · rw [funext (tour_start (i := i) (j := j) hJ x hS σ)]
        exact (ih _ (Finset.erase_ssubset (S.min'_mem hS))).2 _ _ _
    refine ⟨h1, fun z k σ => ?_⟩
    rw [funext (tour_some (i := i) (j := j) hJ x z k S σ)]
    by_cases hk : σ k ∈ S
    · simp only [ite_eq_left hk]
      exact measurable_rest hJ ((ih _ (Finset.erase_ssubset hk)).2 _ _ _) _ _
    · simp only [ite_eq_right hk]
      exact (measurable_rest hJ (h1 σ) _ _).const_mul _

theorem left_integrable {A : Type} (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (y z : I) {P : Finset A} {t : A → (I → ℝ) → ℝ} (ht : ∀ σ ∈ P, Measurable (t σ)) {F₁ : Field I N}
    (hb : ∀ r : I → ℝ, (∀ x, 0 < r x) → r ≤ 1 → ∀ σ ∈ P,
      0 ≤ t σ r ∧ t σ r ≤ ‖full u v hJ i j F₁ r‖) :
    ∀ σ ∈ P, Integrable (left q (t σ)) (link u v hJ y z) := fun σ hσ => by
  refine ((integrable_left h hJ hq hQ y z F₁).norm).mono'
    (measurable_left (ht σ hσ) q).aestronglyMeasurable ?_
  filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single y 1) (Pi.single z 1)] with T hT
  by_cases hT' : T ∈ below q
  · have hr := hb _ (left_pos hT') ((sub_le_self _ hT).trans hQ) σ hσ
    simp only [left, indicator_of_mem hT']
    rw [Real.norm_of_nonneg hr.1]
    exact hr.2
  · simp only [left, indicator_of_notMem hT', norm_zero, le_refl]

/-- A nonnegative decomposition of a mean at all radii is integrated along a bridge. -/
theorem left_spread {A : Type} (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (y z : I) {P : Finset A} {t : A → (I → ℝ) → ℝ} (ht : ∀ σ ∈ P, Measurable (t σ)) {F₁ : Field I N}
    (hb : ∀ r : I → ℝ, (∀ x, 0 < r x) → r ≤ 1 → ∀ σ ∈ P,
      0 ≤ t σ r ∧ t σ r ≤ ‖full u v hJ i j F₁ r‖) :
    (∀ σ ∈ P, 0 ≤ ∫ T, left q (t σ) T ∂link u v hJ y z) ∧ ∀ (F : Field I N) (c : A → ℂ),
      (∀ r : I → ℝ, (∀ x, 0 < r x) → r ≤ 1 → full u v hJ i j F r = ∑ σ ∈ P, c σ * t σ r) →
        ∫ T, left q (full u v hJ i j F) T ∂link u v hJ y z =
          ∑ σ ∈ P, c σ * ((∫ T, left q (t σ) T ∂link u v hJ y z : ℝ) : ℂ) := by
  have hn := raw_nonneg (graph u v J hJ) (Pi.single y 1) (Pi.single z 1)
  have hi := left_integrable h hJ hq hQ y z ht hb
  refine ⟨fun σ hσ => integral_nonneg_of_ae ?_, fun F c hF => ?_⟩
  · filter_upwards [hn] with T hT
    by_cases hT' : T ∈ below q
    · simp only [left, indicator_of_mem hT']
      exact (hb _ (left_pos hT') ((sub_le_self _ hT).trans hQ) σ hσ).1
    · simp only [left, indicator_of_notMem hT', Pi.zero_apply, le_refl]
  · have h1 : ∀ᵐ T ∂link u v hJ y z, left q (full u v hJ i j F) T =
        ∑ σ ∈ P, c σ * ((left q (t σ) T : ℝ) : ℂ) := by
      filter_upwards [hn] with T hT
      by_cases hT' : T ∈ below q
      · simp only [left, indicator_of_mem hT']
        exact hF _ (left_pos hT') ((sub_le_self _ hT).trans hQ)
      · simp only [left, indicator_of_notMem hT', Complex.ofReal_zero, mul_zero,
          Finset.sum_const_zero]
    rw [integral_congr_ae h1, integral_finsetSum _ fun σ hσ => (hi σ hσ).ofReal.const_mul _]
    exact Finset.sum_congr rfl fun σ _ => by rw [integral_const_mul, integral_complex_ofReal]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
