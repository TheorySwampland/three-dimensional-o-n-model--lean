module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Sum

/-! The magnetic square consists of pairs of ordinary windows with equal
spin component. Its mixed mean with a product of double labels is exactly the
sum over paths in the limit. -/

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
  {i j : Fin N} {V : Type} {D g n : ℕ} {α t : ℝ}
  {h : Threshold.BoundaryState β ν} {M : Masses} {A : Filter (ℕ × ℕ)}
  {z : V → Cell} {c : V → ZMod 3} (E : Frame N)

/-- Two ordinary labels in the same component. -/
def duo (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R : ℕ)
    (a : ZMod 3) (f f' : Space → ℝ) (s : SpinConfiguration N) : ℂ :=
  (ordinary E a f).value i j ν (4 * D + 1) R s *
    (ordinary E a f').value i j ν (4 * D + 1) R s

theorem continuous_duo (D R : ℕ) (a : ZMod 3) (f f' : Space → ℝ) :
    Continuous (duo E i j ν D R a f f') :=
  (Chain.continuous_paint _ _ _).mul (Chain.continuous_paint _ _ _)

/-- Magnetic square at lattice radius `R`, with charge `p`. -/
def magnetic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R : ℕ)
    (p : ZMod 3) (t : ℝ) (f f' : Fin n → Space → ℝ) (s : SpinConfiguration N) : ℂ :=
  ∑ k, ∑ a, (t : ℂ) * (chi p a * duo E i j ν D R a (f k) (f' k) s)

theorem continuous_magnetic (D R : ℕ) (p : ZMod 3) (t : ℝ) (f f' : Fin n → Space → ℝ) :
    Continuous (magnetic E i j ν D R p t f f') :=
  continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul (continuous_const.mul (continuous_duo E _ _ a (f k) (f' k)))

variable [Fintype V]

theorem magnetic_mixed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) (t : ℝ) (f f' : Fin n → Space → ℝ) :
    (∫ s, doubles E i j ν D R g z c univ s *
      magnetic E i j ν D R (-1) t f f' s ∂ν.toMeasure) =
    ∑ k, ∑ a, (t : ℂ) * (chi (-1) a * mixed E i j ν D R g z c univ a (f k) (f' k)) := by
  have hi (k : Fin n) (a : ZMod 3) : Integrable (fun s => doubles E i j ν D R g z c univ s *
      ((t : ℂ) * (chi (-1) a * duo E i j ν D R a (f k) (f' k) s))) ν.toMeasure :=
    ((continuous_doubles E D R g z c univ).mul (continuous_const.mul
      (continuous_const.mul (continuous_duo E D R a (f k) (f' k))))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp only [magnetic, mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => hi k a]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun a _ => hi k a]
  refine sum_congr rfl fun a _ => ?_
  rw [mixed, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [duo]
  ring

variable {f f' F F' : Fin n → Space → ℝ}

theorem tendsto_meet [NeBot A] (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (hC : Chain.Colour i j ν)
    (hα : Tendsto (fun r : ℕ × ℕ => Chain.coefficient i j ν r.1) A (𝓝 α))
    (hD : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0) (hz : Apart z)
    (ht : 0 ≤ t) (hf : ∀ k, Matches D g z (f k) (f' k) (F k) (F' k)) (q : ℝ) :
    Tendsto (fun r : ℕ × ℕ => ∫ s, doubles E i j ν D r.1 g z c univ s *
      magnetic E i j ν D r.1 (-1) t f f' s ∂ν.toMeasure)
      A (𝓝 (meet α M g ⟨n, fun k x => t * F k x, F', q⟩ ⟨V, z, c⟩ : ℂ)) := by
  rw [← route_total E hij hA hm α ht hD hc hf q]
  simp only [magnetic_mixed]
  exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun a _ =>
    ((tendsto_mixed E hij hA hm hC hα hD hc hz a univ (hf k).window (hf k).window' (hf k).free
      ).const_mul (chi (-1) a)).const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
