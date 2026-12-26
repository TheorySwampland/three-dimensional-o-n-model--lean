module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Definition

/-! The local weight multiplier on the selected side adds exactly the
terminal contribution of the increased strength to the complex action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Large.Plane (tableWeight shifted)
open Likelihood (bump bump_apply bump_other)

theorem extra_one (G : Graph N V E) (t : E → ℝ) (i : Side E) (z : Path N V E m) :
    Window.extra G t i.1 (scale i.2) z =
      Complex.exp (((Real.exp 1 - 1 : ℝ) : ℂ) *
        Normal.dot (-Chain.shift t i) (Film.center z.1 (i,true) * Polar.last (z.2 (i,true)))
          (Film.source G z.1 (i,true))) := by
  rw [Window.extra, prod_eq_single_of_mem (i.2,true) (mem_univ _)]
  · rcases i with ⟨e, _ | _⟩ <;>
      simp [scale, Window.scale, Window.coupling, Window.angle, Window.read, Window.spin,
        Chain.shift, Film.center, Film.source, Graph.A]
  · intro j _ hj
    simp [scale, Window.scale, hj]

variable [Fintype E]

theorem bump_weight (u v : E → V) (k : Side E → ℝ) (c : Chain.Step E m → ℝ)
    (t : E → ℝ) (i : Side E) (θ : Chain.Vertex V E m → Circle) :
    tableWeight (Chain.χ u v) (Chain.strength (bump k i 1) c) (Chain.bias t) θ =
      tableWeight (Chain.χ u v) (Chain.strength k c) (Chain.bias t) θ *
        Complex.exp (((Real.exp 1 - 1 : ℝ) : ℂ) *
          ((k i : ℂ) * shifted (Chain.χ u v (.inl i)) (Chain.shift t i) θ)) := by
  rw [tableWeight, tableWeight, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [add_comm, ← sub_eq_iff_eq_add, ← sum_sub_distrib,
    sum_eq_single_of_mem (.inl i) (mem_univ _)]
  · simp only [Chain.strength, Chain.bias, Sum.elim_inl, bump_apply]
    push_cast
    ring
  · rintro (j | a) _ h
    · have hj : j ≠ i := fun he => h (congrArg Sum.inl he)
      simp [Chain.strength, bump_other hj]
    · simp [Chain.strength]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
