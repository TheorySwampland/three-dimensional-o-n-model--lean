module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Direction

/-! At fixed order all mixed words with an even number of double labels are bounded
off the diagonals, nullcone/diagram.md (3). In particular this applies to every reflected
square used by the slab argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {m : Fin N} {f : Fin n → Fin N → ℝ} {κ Λ : ℝ}

open Selector
open Selector.Circle (skew word_nonneg)

/-- The bound from the constant and quadratic coefficients, for an arbitrary even subset. -/
theorem optional_cap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hn : Even n)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) {D : Finset (Fin n)} (hD : Even D.card)
    {x : Fin n → Site} {R : ℕ} {c C M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hlo : c ≤ Circle.word i j ν R f x Finset.univ ∅)
    (hhi : Circle.word i j ν R f x Finset.univ ∅ ≤ C)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ S ∈ D.powersetCard 2,
      (∏ k ∈ S, w k) * Circle.word i j ν R f x Finset.univ S ≤ M) :
    (∏ k ∈ D, w k) * Circle.word i j ν R f x Finset.univ D ≤
      C * (max 1 (2 ^ n * M / c)) ^ n := by
  have hC := hc.trans_le (hlo.trans hhi)
  have h1 : 1 ≤ max 1 (2 ^ n * M / c) := le_max_left _ _
  obtain ⟨a,ha⟩ := hD
  have han : a ≤ n := by have := D.card_le_univ; rw [Fintype.card_fin] at this; omega
  rcases Nat.eq_zero_or_pos a with rfl | ha'
  · have he : D = ∅ := Finset.card_eq_zero.mp ha
    rw [he,Finset.prod_empty,one_mul]
    exact hhi.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ h1))
  have hap : (1:ℝ) ≤ a := by exact_mod_cast ha'
  refine (word_optional h hij hf R x ha' hn D (by omega) hw (hc.trans_le hlo)).trans ?_
  have h2 : (D.powersetCard 2).card ≤ 2 ^ n := by
    have h3 : D.powersetCard 2 ⊆ D.powerset := fun S hS =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
    exact (Finset.card_le_card (h3.trans
      (Finset.powerset_mono.mpr (Finset.subset_univ _)))).trans_eq (by simp)
  have hs : ∑ S ∈ D.powersetCard 2, (∏ k ∈ S, w k) * Circle.word i j ν R f x Finset.univ S ≤
      2 ^ n * M := (Finset.sum_le_card_nsmul _ _ M ht).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hM.le)
  have h0 : 0 ≤ ∑ S ∈ D.powersetCard 2, (∏ k ∈ S, w k) * Circle.word i j ν R f x Finset.univ S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hw _)
      (word_nonneg h hij hf (Growth.double_pos h hij R).le _ _ _)
  have hw' := hc.trans_le hlo
  refine mul_le_mul hhi ((pow_le_pow_left₀ (by positivity) ?_ a).trans
    (pow_le_pow_right₀ h1 han)) (by positivity) hC.le
  refine le_trans ?_ (le_max_right _ _)
  exact div_le_div₀ (by positivity) hs hc (hlo.trans (le_mul_of_one_le_left hw'.le hap))

/-- All directions are allowed on a separated table. Both the number of sites and the
number of doubled sites are even. -/
theorem scattered_even (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : IsFree i j ν) (n : ℕ) (hn : Even n) (κ Λ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (x : Fin n → Site) (f : Fin n → Fin N → ℝ)
      (D : Finset (Fin n)), Scattered κ Λ R x → Admissible i f D → Even D.card →
        Circle.word i j ν R f x Finset.univ D ≤ C := by
  obtain ⟨g,_,hg,_,_,hp⟩ := Duration.fixed_directions hij hm hjm n
  have hg' (k) := (hg k).le
  obtain ⟨A,hA,h1⟩ := compare_direction h hij hg' hp
  obtain ⟨c,hc,h2⟩ := scattered_floor h hij hf n g κ Λ hn hκ hg' hp
  obtain ⟨M,hM,h3⟩ := Duration.word_bound h hij (hf.bounded h hij) n κ Λ hκ
  refine ⟨A * (M * (max 1 (2 ^ n * M / c)) ^ n),by positivity,?_⟩
  filter_upwards [h2,h3] with R hl hu x f D hx hf hD
  have h4 (S : Finset (Fin n)) (hS : S.card ≤ 2) :
      Circle.word i j ν R g x Finset.univ S ≤ M :=
    hu _ _ _ _ hg' (fun k _ => hg k) (Finset.subset_univ S) hS
      (fun k _ => hx.1 k) fun k _ l _ => hx.2 k l
  refine (h1 R x f D hf).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  have h5 := optional_cap h hij hn hg' hD hc hM (hl x hx) (h4 ∅ (by simp))
    (w := fun _ => 1) (fun _ => zero_le_one) (fun S hS => by
      simpa only [Finset.prod_const_one,one_mul] using h4 S (Finset.mem_powersetCard.mp hS).2.le)
  simpa only [Finset.prod_const_one,one_mul] using h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
