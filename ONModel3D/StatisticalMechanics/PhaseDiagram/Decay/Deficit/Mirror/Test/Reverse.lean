module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Slice

/-! Reflecting the whole point family preserves its cumulants. It allows the second end of a fine mark to be retained while its first end fixes the grid. -/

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

open Cumulant.Count (kernel)

theorem kernel_reflect (hr : IsReflectionPositiveState ν.toMeasure)
    {δ : Type} [DecidableEq δ] [Fintype δ] (p : ℤ) (x : δ → Site) :
    kernel i j ν (fun a => reflect p (x a)) = kernel i j ν x := by
  unfold kernel Tensor.joint Tensor.cumulant
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun B _ => ?_)
  exact Ratio.Trace.Shift.integral_preserving (flip_preserving hr p)
    (continuous_finsetProd B fun a _ => Cumulant.Model.continuous_amp i j (x a))

theorem term_reflect (hr : IsReflectionPositiveState ν.toMeasure)
    (p : ℤ) (π : Finpartition (ends D)) (x : Endpoint f n → Site) :
    Block.term i j ν π (fun a => reflect p (x a)) = Block.term i j ν π x :=
  prod_congr rfl fun _ _ => kernel_reflect hr p _

theorem reflect_distance (p : ℤ) (x y : Site) (c : Fin 3) :
    |(reflect p x c:ℝ) - reflect p y c| = |(x c:ℝ)-y c| := by
  fin_cases c <;> simp [reflect]
  exact abs_sub_comm _ _

theorem allowed_reverse {π : Finpartition (ends D)}
    (hz : ∀ a : Fin f, (z (.inl a)).2.2 = 0)
    (hc : ∀ P ∈ π.parts, ¬ Within group P) :
    Block.Allowed π (Box.front z)ᶜ (ends (shifted f n)) := by
  intro P hP
  obtain ⟨h₁,h₂⟩ := Box.allowed hz hc P hP
  refine ⟨h₁,fun hs => h₂ ?_⟩
  rcases hs with hs | hs
  · exact .inr (disjoint_left.2 fun _ hm => mem_compl.1 (hs hm))
  · left
    exact fun _ hm => by_contra fun he => disjoint_left.1 hs hm (mem_compl.2 he)

variable {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)}

theorem reverse_side {U : Finset (Endpoint f n)} {a : Bool}
    (hf : Box.Fiber A K W r D u Z) (hh : ∀ k : Fin f, (.inl k,a) ∈ U) :
    Block.Determines (ends D) U (ends (shifted f n)) Z
      (fun z t => reflect A.p (place A.p (A.w ∘ r) z t)) := by
  intro z hz z' hz' he t ht hne
  exact congrArg _ (hf.determines a hh _ hz _ hz'
    (fun i hi hh => Box.reflect_inj (he i hi hh)) t ht hne)

/-- A fine insertion is physically on the back copy of the original layout. -/
structure Reverse (A : Layout B f) (g W l d : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n))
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
  plan : Bundle.Plan motion hit (ends D) (Box.front z)ᶜ H
    (fun u a => reflect A.p (place A.p (A.w ∘ r) (Q.draw e z u.val) a))
    origin axis lo hi A.p ⌊(W:ℝ)/(l:ℝ)^20⌋₊ g
  cost : Bundle.mass rule ≤ mass
  bonus : Bundle.bonus l d (2 * #D) mass rule ≤ X

theorem Reverse.sum (h : Reverse A g W l d r D Q e H X z) (F : (Tag f n → Mark) → ℝ) :
    run Q e z F = ∑ u : Touch.Choice h.rule, Bundle.weight h.rule u * F (Q.draw e z u.val) := by
  rw [run,← h.nodes, ← sum_attach]
  refine sum_congr rfl fun u _ => ?_
  simp only [Bundle.weight,Chart.coeff,h.weight]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test
end
