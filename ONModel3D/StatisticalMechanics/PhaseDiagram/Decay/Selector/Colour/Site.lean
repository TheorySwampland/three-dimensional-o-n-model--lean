module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Cycle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Hoelder

/-! The diagonal labels on the finite tori. The factor for each neutral cycle is
three halves. Simultaneous relabelling allows any finite type of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n : ℕ} {V : Type} [Fintype V] (E : Frame N)

/-- A diagonal double label with cyclic charge. -/
def tensor (p : ZMod 3) (f : Space → ℝ) : Chain.Paint N := .tensor (Matrix.diagonal (color E p)) f

theorem pure {p : ZMod 3} (hp : p ≠ 0) (f : Space → ℝ) : (tensor E p f).Pure := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.trace_diagonal, color_sum E hp]

/-- Site observable before sampling the window. -/
def point (p : ZMod 3) (s : Spin N) : ℂ := ∑ a, color E p a * (s.val a : ℂ) ^ 2

theorem spin (p : ZMod 3) (f : Space → ℝ) (s : Spin N) : (tensor E p f).spin s = point E p s := by
  simp [tensor, Chain.Paint.spin, Matrix.diagonal_apply, point, sq]

theorem continuous_point (p : ZMod 3) (x : Site) :
    Continuous fun s : SpinConfiguration N => point E p (s x) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp
      (continuous_spin N x))).pow 2)

theorem turn_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (k : ℕ) (x : Fin n → Site) {c : Fin n → ZMod 3} (hc : ∀ v, c v ≠ 0) :
    Circle.turn β k (fun s => ∏ v, point E (c v) (s (x v))) =
      ((∑ σ ∈ neutral c, (3 / 2) ^ turns σ * Circle.load h i j k x σ : ℝ) : ℂ) := by
  have ht : Circle.turn β k (fun s => ∏ v, point E (c v) (s (x v))) =
      Circle.mom Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
        (Circle.marks (fun v => color E (c v)) (fun v => dyadicProjection k (x v)) univ) 1 := by
    rw [Circle.mom_one, Circle.turn]
    refine congrArg _ (funext fun s => ?_)
    simp only [Circle.marks, Circle.mark, point, map_mul, map_pow, map_prod, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl
  rw [ht, Circle.mom_marks hij (Circle.strength h k) _ _ fun v => color_sum E (hc v)]
  push_cast
  have hn : neutral c = (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ v, σ v ≠ v).filter
      (fun σ => Quiet σ c) := by ext; simp [neutral]
  rw [hn]
  conv_rhs => rw [sum_filter]
  refine sum_congr (by ext; simp) fun σ hσ => ?_
  rw [cycle_color E (mem_filter.mp hσ).2 c]
  split_ifs <;> simp [Circle.load]

theorem tendsto_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (e : V ≃ Fin (Fintype.card V)) (x : V → Site) {c : V → ZMod 3} (hc : ∀ v, c v ≠ 0) :
    Tendsto (fun k => ((∑ σ ∈ neutral c, (3 / 2) ^ turns σ *
      Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) : ℝ) : ℂ)) atTop
      (𝓝 (∫ s, ∏ v, point E (c v) (s (x v)) ∂ν.toMeasure)) := by
  refine (Circle.tendsto_turn h (continuous_finsetProd _ fun v _ =>
    continuous_point E (c v) (x v))).congr fun k => ?_
  have he (s : SpinConfiguration N) : (∏ v, point E (c v) (s (x v))) =
      ∏ v, point E ((c ∘ e.symm) v) (s ((x ∘ e.symm) v)) := by
    exact Fintype.prod_equiv e _ _ fun _ => by simp
  simp_rw [he]
  rw [turn_point (c := c ∘ e.symm) E h hij k (x ∘ e.symm) fun v => hc (e.symm v)]
  refine congrArg Complex.ofReal (sum_equiv e.permCongr (neutral_map e c) fun σ hσ => ?_).symm
  rw [turns_map e (mem_filter.mp hσ).2.1]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
