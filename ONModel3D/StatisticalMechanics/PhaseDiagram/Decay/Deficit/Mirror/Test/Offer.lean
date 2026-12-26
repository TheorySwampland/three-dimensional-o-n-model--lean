module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Signed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Weight

/-! Admissible choices of signed displacement on the base marks of a fixed grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test

open Finset

open MeasureTheory
open Resample (Chart)
open Box (ends shifted)
open Mirror.Insert (Rule)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Table.Partition (Within)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α] {Q : Chart Λ α}
  {e : Λ ↪ Tag f n} {H : Finset (Endpoint f n)} {l d J : ℕ} {C Y X : ℝ}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The affected fine endpoints are in the front copy. -/
def Front (H : Finset (Endpoint f n)) := ∀ a : Fin f, (.inl a,false) ∉ H

/-- A verified insertion plan, including its price and the relation with the marks. -/
structure Offer (A : Layout B f) (g W l d : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n))
    (Q : Chart Λ α) (e : Λ ↪ Tag f n) (H : Finset (Endpoint f n)) (X : ℝ)
    (z : Tag f n → Mark) where
  rule : Rule Λ α
  motion : Sheet.Motion rule
  origin : Touch.Choice rule
  hit : Λ → Finset (Endpoint f n)
  axis : Normal
  lo : Λ → ℤ
  hi : Λ → ℤ
  mass : ℝ
  nodes : rule.nodes = Q.nodes
  weight : ∀ a, rule.weight a = Q.weight a (z (e a))
  reset : Q.draw e z origin.val = z
  plan : Bundle.Plan motion hit (ends D) (Box.front z ∪ H) H
    (fun u => place A.p (A.w ∘ r) (Q.draw e z u.val)) origin axis lo hi A.p ⌊(W:ℝ)/(l:ℝ)^20⌋₊ g
  cost : Bundle.mass rule ≤ mass
  bonus : Bundle.bonus l d (2 * #D) mass rule ≤ X

/-- One signed average of an arbitrary function of all positions. -/
def run (Q : Chart Λ α) (e : Λ ↪ Tag f n) (z : Tag f n → Mark)
    (F : (Tag f n → Mark) → ℝ) :=
  ∑ u ∈ Fintype.piFinset Q.nodes, Q.coeff e z u * F (Q.draw e z u)

theorem Offer.sum (h : Offer A g W l d r D Q e H X z) (F : (Tag f n → Mark) → ℝ) :
    run Q e z F = ∑ u : Touch.Choice h.rule, Bundle.weight h.rule u * F (Q.draw e z u.val) := by
  rw [run,← h.nodes, ← sum_attach]
  refine sum_congr rfl fun u _ => ?_
  simp only [Bundle.weight,Chart.coeff,h.weight]

theorem allowed (hz : ∀ a : Fin f, (z (.inl a)).2.2 = 0)
    (hh : Front H) {π : Finpartition (ends D)} (hc : ∀ P ∈ π.parts, ¬ Within group P) :
    Block.Allowed π (Box.front z ∪ H) (ends (shifted f n)) := by
  have ha := Box.allowed hz hc
  intro P hP
  refine ⟨(ha P hP).1, fun hs => ?_⟩
  rcases hs with hs | hs
  · by_cases he : ∃ x ∈ P, x ∈ ends (shifted f n)
    · exact he
    · refine (ha P hP).2 (.inl ?_)
      push Not at he
      rintro ⟨a | a,t⟩ hi
      · cases t
        · exact (mem_union.1 (hs hi)).resolve_right (hh _)
        · simp [Box.mem_front,hz]
      · exact (he _ hi (by apply mem_over.2; exact Box.mem_shifted)).elim
  · exact (ha P hP).2 (.inr (hs.mono_right subset_union_left))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test
end
