module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Change

/-! The local lift commutes with replacement when applied to the source of the selected position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

variable (I : Finset E) (j : Site V E) (x y : Base N V E) (C δ θ : ℝ) (neg : Bool)

theorem fresh_move (hp : patch G I j) :
    Fill.replace G I x (move G C δ θ neg j y) = move G C δ θ neg j (Fill.replace G I x y) := by
  cases j with
  | inl i =>
    change i ∈ Fill.X G I at hp
    refine Prod.ext ?_ rfl
    funext v
    by_cases hv : v = i
    · subst v
      simp [move,Fill.replace,single,hp]
    · simp [move,Fill.replace,single,hv,Finset.piecewise]
  | inr e =>
    change e ∈ I at hp
    refine Prod.ext rfl ?_
    funext l
    obtain ⟨f,p⟩ := l
    by_cases hf : f = e
    · subst f
      simp [move,Fill.replace,row,single,hp,Finset.piecewise]
    · simp [move,Fill.replace,row,single,hf,Finset.piecewise]

theorem original_move (hp : ¬patch G I j) :
    Fill.replace G I (move G C δ θ neg j x) y = move G C δ θ neg j (Fill.replace G I x y) := by
  cases j with
  | inl i =>
    change i ∉ Fill.X G I at hp
    refine Prod.ext ?_ rfl
    funext v
    by_cases hv : v = i
    · subst v
      simp [move,Fill.replace,single,hp]
    · simp [move,Fill.replace,single,hv,Finset.piecewise]
  | inr e =>
    change e ∉ I at hp
    refine Prod.ext rfl ?_
    funext l
    obtain ⟨f,p⟩ := l
    by_cases hf : f = e
    · subst f
      simp [move,Fill.replace,row,single,hp,Finset.piecewise]
    · simp [move,Fill.replace,row,single,hf,Finset.piecewise]

theorem output (p : Integrate.Pair N V E m) :
    Bands.output G I (couple G C δ θ neg j I p) = revise G C δ θ neg j (Bands.output G I p) := by
  unfold couple
  split
  · exact Prod.ext (fresh_move G I j p.1.1 p.2.1 C δ θ neg ‹_›) rfl
  · exact Prod.ext (original_move G I j p.1.1 p.2.1 C δ θ neg ‹_›) rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
