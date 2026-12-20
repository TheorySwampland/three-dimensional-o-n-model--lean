module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Cluster
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Pair
import Mathlib.Tactic.FieldSimp

/-! The mass of the sourced graph and the reveal estimate, equation (7)
in continuity/scalar-variance/finite.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical

variable {β : ℝ} {l r m L : ℕ} {x y : Site} {A : Finset (Finset Site)}

theorem sum_H_event (β : ℝ) (l : ℕ) (p : Index l) (S : Set (Bits l)) :
    (∑ o : Bits l with o ∈ S, H β l p o) =
      ∑ D : Bits l with allowed p D, ∑ F : Bits l with allowed 0 F,
        mass (Real.tanh β) D * mass (Real.tanh β) F *
          Reveal.prob ((Real.tanh β)^2) {ω | mask D F ω ∈ S} := by
  unfold H
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_comm, Reveal.prob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]
  by_cases h : mask D F ω ∈ S <;> simp [Set.indicator, h]

theorem clusters_total (hb : 0 ≤ β) (hx : x ∈ box l) (hy : y ∈ box l) :
    (clusters β l x y).real Set.univ = readings (vol true β l) (pair x y) := by
  rw [clusters_real hb, ← Finset.sum_div, sum_H_event]
  simp only [Set.mem_univ, Set.ofPred_true, Reveal.prob_univ, mul_one,
    ← Finset.mul_sum, sum_zero, ← Finset.sum_mul, allowed_pair, sum_sourced β hx hy]
  have hk := k_pos l β
  field_simp

theorem clusters_le (hb : 0 ≤ β) (hx : x ∈ box l) (hy : y ∈ box l)
    (S : Set (Bits l)) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ D : Bits l, sourced D x y → ∀ F : Bits l,
      Reveal.prob ((Real.tanh β)^2) {ω | mask D F ω ∈ S} ≤ q) :
    (clusters β l x y).real S ≤ q := by
  have ht : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  have hu : (clusters β l x y).real Set.univ ≤ 1 :=
    (clusters_total hb hx hy).trans_le ((le_abs_self _).trans (abs_readings_pair _ _ _))
  refine le_trans ?_ (mul_le_of_le_one_left hq hu)
  rw [clusters_real hb, clusters_real hb, ← Finset.sum_div, ← Finset.sum_div,
    sum_H_event, sum_H_event, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun D hD => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun F _ => ?_
  simp only [Set.mem_univ, Set.ofPred_true, Reveal.prob_univ, mul_one]
  exact mul_le_mul_of_nonneg_left (h D ((allowed_pair D x y).mp (Finset.mem_filter.mp hD).2) F)
    (mul_nonneg (mass_nonneg ht D) (mass_nonneg ht F))

theorem clusters_reveal_le (hb : 0 ≤ β) (hx : x ∈ box l) (hy : y ∈ box l)
    (hl : dist x y = (L:ℝ))
    (hgood : ∀ C ∈ A, C.card = m ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
      (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hinside : ∀ C ∈ A, cells r C ⊆ box l) :
    (clusters β l x y).real {o | x ∉ component o ∧ o ∉ bad r m A component} ≤
      (1-((Real.tanh β)^2)^(3*(2*r+1)^3))^((m+1)/2) := by
  have hp : (Real.tanh β)^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _, (Real.tanh_sq_lt_one _).le⟩
  refine clusters_le hb hx hy _ (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)) _)
    fun D hD F => ?_
  simpa only [Set.mem_ofPred_eq, bad, component_mask] using
    hD.reveal_le F hp hl hgood hpath hinside

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
