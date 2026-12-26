module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Scalar
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Graph

/-! The graph of a prism with the tilted plane first and the
exchange plane second. Every vertex labels three directed edges,
each with two terminal sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap action uniform side torusGain)
open Moderate.Coupling (Distinct)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M : ℕ}

abbrev Edge (n M : ℕ) := Five.Prism.Site n M × Fin 3

def graph (hβ : 0 < β) (hd : Distinct a b c d) (n M : ℕ) :
    Graph N (Five.Prism.Site n M) (Edge n M) :=
  ⟨Prod.fst, Large.target (prismMap n M), β, hβ, a, b, c, d, hd⟩

theorem twist (ht : 0 ≤ t) (e : Edge n M) : |t * uniform e| ≤ t := by
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (Moderate.Closure.abs_uniform_le e)

theorem card_site_nat (n M : ℕ) [NeZero n] [NeZero M] :
    Fintype.card (Five.Prism.Site n M) = n * M^2 := by
  simp only [Five.Prism.Site, Fintype.card_prod, ZMod.card, sq]

theorem card_side_nat (n M : ℕ) [NeZero n] [NeZero M] :
    Fintype.card (Leaf.Side (Edge n M)) = 6 * Fintype.card (Five.Prism.Site n M) := by
  simp only [Leaf.Side, Edge, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

theorem card_site (n M : ℕ) [NeZero n] [NeZero M] :
    (Fintype.card (Five.Prism.Site n M) : ℝ) = n * (M:ℝ)^2 := by
  exact_mod_cast card_site_nat n M

theorem card_side (n M : ℕ) [NeZero n] [NeZero M] :
    (Fintype.card (Leaf.Side (Edge n M)) : ℝ) = 6 * Fintype.card (Five.Prism.Site n M) := by
  exact_mod_cast card_side_nat n M

variable [NeZero n] [NeZero M] (hβ : 0 < β) (hd : Distinct a b c d)

theorem degree : Fill.Degree (graph hβ hd n M) := by
  intro x
  have h := Moderate.Closure.degree_le zero_le_one (prismMap n M) x
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_one] at h
  exact_mod_cast h

theorem H_eq : (graph hβ hd n M).H = action β (prismMap n M) :=
  (Large.Plane.action_eq _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism
end
