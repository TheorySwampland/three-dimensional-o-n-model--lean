module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Relabel

/-! Removing all pairs in thin coordinate slices before taking the lattice limit, first
for the upper densities and then on the tori with any numbering of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {m : Fin N}

theorem density_slice (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hF : Chain.IsFree i j ν) (L n : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∀ σ : Equiv.Perm (Fin n), (∀ v, σ v ≠ v) →
      (∑ x ∈ tables L R (Fin n) with Crowded κ R x,
        (1 / (R : ℝ) ^ 3) ^ n * density h i j R x σ) ≤ ε := by
  obtain ⟨f, _, hf, _, _, hp⟩ := fixed_directions hij hm hjm n
  have h1 (σ : Equiv.Perm (Fin n)) : ∃ C : ℝ, (∀ v, σ v ≠ v) →
      ∀ R x, density h i j R x σ ≤ C * Circle.word i j ν R f x univ univ := by
    by_cases hσ : ∀ v, σ v ≠ v
    · obtain ⟨C, _, hC⟩ := density_le_fixed h hij hf hp σ hσ
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun hn => (hσ hn).elim⟩
  choose c hc using h1
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  let C := max B 1
  have hC : 0 < C := lt_max_of_lt_right one_pos
  obtain ⟨κ, hk, h2⟩ := word_slice h hij hF L n hL (div_pos hε hC)
  refine ⟨κ, hk, ?_⟩
  filter_upwards [h2] with R hR σ hσ
  have h3 := (le_div_iff₀' hC).mp (hR f hf)
  rw [mul_sum] at h3
  refine le_trans (sum_le_sum fun x _ => ?_) h3
  rw [mul_left_comm C]
  have h4 : c σ ≤ C := (hB ⟨σ, rfl⟩).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left ((hc σ hσ R x).trans (mul_le_mul_of_nonneg_right h4
    (word_nonneg h hij (fun l => (hf l).le) ((Growth.profile h hij).double_pos R).le _ _ _)))
      (by positivity)

theorem load_slice (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hF : Chain.IsFree i j ν) (L n : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (_ : Fintype.card V = n) (e : V ≃ Fin (Fintype.card V))
        (σ : Equiv.Perm V), (∀ v, σ v ≠ v) →
      (∑ x ∈ Fintype.piFinset (fun _ : V => box (L * R)) with
        ∃ v w : V, v ≠ w ∧ ∃ a : Fin 3, |(x v a : ℝ) - x w a| ≤ κ * R,
        (1 / (R : ℝ) ^ 3) ^ Fintype.card V *
          (Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) / double i j ν R ^ Fintype.card V)) ≤ ε := by
  obtain ⟨κ, hk, h1⟩ := density_slice h hij hm hjm hF L n hL (half_pos hε)
  refine ⟨κ, hk, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with R hR hR1
  let T := (tables L R (Fin n)).filter (Crowded κ R)
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ σ : Equiv.Perm (Fin n), (∀ v, σ v ≠ v) →
      (∑ x ∈ T, (1 / (R : ℝ) ^ 3) ^ n *
        (Circle.load h i j k x σ / double i j ν R ^ n)) ≤ ε := by
    refine Filter.eventually_all.mpr fun σ => ?_
    have hw : (1 / (R : ℝ) ^ 3) ^ n ≤ 1 := pow_le_one₀ (by positivity)
      (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hR1)))
    filter_upwards [sum_load_le h hij R σ T (w := fun _ => (1 / (R : ℝ) ^ 3) ^ n)
      (fun _ _ => ⟨by positivity, hw⟩) (half_pos hε)] with k hk' hσ
    exact hk'.trans ((add_le_add (hR σ hσ) le_rfl).trans_eq (add_halves ε))
  filter_upwards [h2] with k hk' V _ hv e σ hσ
  subst n
  have h3 := hk' (e.permCongr σ) (permCongr_ne e hσ)
  refine le_trans ?_ ((sum_relabel_crowded κ L R e (fun x => (1 / (R : ℝ) ^ 3) ^ Fintype.card V *
    (Circle.load h i j k x (e.permCongr σ) / double i j ν R ^ Fintype.card V))).trans_le h3)
  exact le_of_eq (sum_congr (by ext x; rw [mem_filter, mem_filter]; rfl) (fun _ _ => rfl))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
