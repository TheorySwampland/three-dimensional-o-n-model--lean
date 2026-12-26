module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Clean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Route

/-! Iterating the contraction down to an arbitrary set of unvisited cells.
The mean on those cells is retained, including the empty mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark (Masses Converges)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {V : Type} {D g : ℕ} {α : ℝ} {f f' : Space → ℝ}
  {h : Threshold.BoundaryState β ν} {M : Masses} {A : Filter (ℕ × ℕ)}
  {z : V → Cell} {c : V → ZMod 3}

/-- Each step multiplies the previous potential by the new window. -/
def walk (g : ℕ) : (Space → ℝ) → List Cell → Space → ℝ
  | f, [] => f
  | f, x :: l => walk g (step g x f) l

/-- Mean of all the unvisited cells. -/
def rest (M : Masses) (g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V) : ℝ :=
  mean (M g S) (fun v => z v) (fun v => c v)

/-- Value after a choice of all the contractions in order. -/
def route (α : ℝ) (M : Masses) (g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V)
    (a : ZMod 3) (f f' : Space → ℝ) (l : List V) : ℂ :=
  chi (∑ v ∈ l.toFinset, c v) a *
    ((α ^ l.length * Hit.pair f' (walk g f (l.map z)) * rest M g z c (S \ l.toFinset) : ℝ) : ℂ)

theorem route_nil (α : ℝ) (M : Masses) (g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V)
    (a : ZMod 3) (f f' : Space → ℝ) :
    route α M g z c S a f f' [] = (Hit.pair f' f : ℂ) * rest M g z c S := by
  simp [route, walk, chi_zero]

theorem route_cons (α : ℝ) (M : Masses) (g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V)
    (a : ZMod 3) (f f' : Space → ℝ) (v : V) {l : List V} (hl : l ∈ routes (S.erase v)) :
    route α M g z c S a f f' (v :: l) = (α : ℂ) * (chi (c v) a *
      route α M g z c (S.erase v) a (step g (z v) f) f' l) := by
  have hv : v ∉ l.toFinset := fun h => notMem_erase _ _ ((mem_routes.mp hl).2 _ (List.mem_toFinset.mp h))
  have he : S \ insert v l.toFinset = S.erase v \ l.toFinset := by
    apply Finset.ext
    intro w
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [route, route, List.toFinset_cons, sum_insert hv, chi_add, he, List.length_cons, pow_succ,
    List.map_cons, walk]
  push_cast
  ring

variable (E : Frame N)

theorem tendsto_rest (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0)
    (S : Finset V) :
    Tendsto (fun a : ℕ × ℕ => ∫ s, doubles E i j ν D a.1 g z c S s ∂ν.toMeasure)
      A (𝓝 (rest M g z c S : ℂ)) := by
  refine (tendsto_doubles E hij hA hm (z := fun v : S => z v) (c := fun v => c v)
    (fun v => hD v) (fun v => hc v)).congr fun a => ?_
  refine integral_congr_ae (.of_forall fun s => ?_)
  rw [doubles, doubles, ← prod_coe_sort S]

theorem tendsto_mixed (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (hC : Chain.Colour i j ν)
    (hα : Tendsto (fun r : ℕ × ℕ => Chain.coefficient i j ν r.1) A (𝓝 α))
    (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0) (hz : Apart z)
    (a : ZMod 3) (S : Finset V) (hf : Window D f) (hf' : Window D f') (hs : Free g z S f f') :
    Tendsto (fun r : ℕ × ℕ => mixed E i j ν D r.1 g z c S a f f') A
      (𝓝 (∑ l ∈ routes S, route α M g z c S a f f' l)) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    have h1 := (contract E hC hD hc hz hf hf' hs a).comp (State.lattice_radius.mono_left hA)
    have h2 := (tendsto_rest E hij hA hm hD hc S).const_mul (Hit.pair f' f : ℂ)
    have h3 := tendsto_finsetSum S fun v hv =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hα).mul
        ((ih _ (erase_ssubset hv) (step_window (hD v) hf) (hs.erase hz hv)).const_mul (chi (c v) a))
    have h4 := h1.add (h2.add h3)
    simp only [Function.comp_apply, sub_add_cancel, zero_add] at h4
    rw [sum_cons, route_nil]
    simp only [mul_sum] at h4
    convert h4 using 2
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun v _ =>
      sum_congr rfl fun l hl => route_cons α M g z c S a f f' v hl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
