module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Quadrature

/-! The square used for a coarse region is the finite sum over a
sufficiently fine dyadic subdivision. The weight of a node is its cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology


variable {g₀ g D b : ℕ} {U : Finset Cell} {ε : ℝ}

/-- Numbering the cells for the finite list of windows. -/
def nodes (g : ℕ) (U : Finset Cell) (a : Fin (Fintype.card U)) : Space :=
  sample g ((Fintype.equivFin U).symm a)

theorem sum_nodes (g : ℕ) (U : Finset Cell) (f : Space → ℝ) :
    ∑ a, f (nodes g U a) = ∑ x ∈ U, f (sample g x) := by
  rw [← sum_coe_sort U]
  exact (Fintype.equivFin U).symm.sum_comp (fun x : U => f (sample g x))

def table (b g : ℕ) (U : Finset Cell) : Square := square b (nodes g U) (side g ^ 3)

theorem fair_table (hU : ∀ x ∈ U, ∀ p ∈ room g x, Node D b p) : Fair D b (table b g U) :=
  ⟨_, nodes g U, _, pow_pos (side_pos g) 3,
    fun a => hU _ ((Fintype.equivFin U).symm a).prop _ (sample_mem _ _), rfl⟩

theorem table_rays (b g : ℕ) (U : Finset Cell) (y : Space) :
    (∑ k, (table b g U).first k y * (table b g U).second k y) = rays b g U y := by
  simp only [table, square, mul_assoc, ← sq]
  exact sum_nodes g U (fun p => side g ^ 3 * potential b p y ^ 2)

theorem table_norm (b g : ℕ) (U : Finset Cell) :
    (table b g U).norm = 6 * ∑ x ∈ U, side g ^ 3 * rays b g U (sample g x) := by
  simp only [table, square]
  rw [sum_comm]
  have h1 (y : Space) := sum_nodes g U (fun p => potential b p y ^ 2)
  simp only [h1]
  rw [sum_nodes g U (fun y => ∑ x ∈ U, potential b (sample g x) y ^ 2)]
  simp only [rays, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem tolerance {s : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ s * δ ≤ ε ∧ 6 * (s * (s * δ)) ≤ ε := by
  let δ := ε / (1 + s + 6 * s ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 : δ * (1 + s + 6 * s ^ 2) = ε := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ, hδ, by nlinarith [mul_nonneg (sq_nonneg s) hδ.le],
    by nlinarith [mul_nonneg hs hδ.le]⟩

theorem approximation (hU : U ⊆ half D b g₀) (hε : 0 < ε) :
    ∃ Q, Fair D b Q ∧
      (∀ p ∈ U, ∀ y ∈ room g₀ p,
        |∑ k, Q.first k y * Q.second k y - (echo g₀ U y).toReal| ≤ ε) ∧
      |Q.norm - 6 * (core_square g₀ U).toReal| ≤ ε := by
  obtain ⟨δ, hδ, h1, h2⟩ := tolerance (size_nonneg g₀ U) hε
  obtain ⟨g, hg, h⟩ := ((eventually_ge_atTop g₀).and (oscillation D b hδ)).exists
  let P := refine_cells g₀ g U
  have hp : ∀ x ∈ P, ∀ y ∈ room g x, Node D b y := node_refine hg hU
  have hs : size g P = size g₀ U := card_refine hg
  refine ⟨table b g P, fair_table hp, fun p hu y hy => ?_, ?_⟩
  · have hn := node_room (hU hu) hy
    have hd : dist y y ≤ 3 * side g := by rw [dist_self]; exact mul_nonneg (by norm_num) (side_pos _).le
    rw [table_rays, ← Capacity.echo_refine hg U]
    exact (echo_error hδ.le h hp hn hn hd).2.trans (by rwa [hs])
  · rw [table_norm, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      ← Capacity.core_refine hg U]
    exact (mul_le_mul_of_nonneg_left (core_error hδ.le h hp) (by norm_num : (0 : ℝ) ≤ 6)
      ).trans (by rwa [hs])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
