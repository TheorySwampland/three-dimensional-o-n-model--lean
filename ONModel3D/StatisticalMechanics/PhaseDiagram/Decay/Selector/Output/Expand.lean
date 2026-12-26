module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Polar

/-! Expansion of a pair of replacement errors. Stationarity moves the
first window to the origin, leaving a function of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Far.Constant (leaf)
open Duration (Window window windowed unit spread)
open Ratio.Trace (slide slide_apply)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def difference (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ)
    (x : Site) (s : SpinConfiguration N) : ℂ :=
  window i j (unit x) s ^ 2 / (relative i j ν n : ℂ) - window i j (leaf n w x) s ^ 2

theorem continuous_difference (n w : ℕ) (x : Site) : Continuous (difference i j ν n w x) :=
  ((Duration.continuous_window _ _ _).pow 2).div_const _ |>.sub
    ((Duration.continuous_window _ _ _).pow 2)

theorem expand_pair (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (n w : ℕ) (x y : Site) :
    (∫ s, difference i j ν n w x s * conj (difference i j ν n w y s) ∂ν.toMeasure).re =
      (windowed i j ν {unit x, unit x} {unit y, unit y} / relative i j ν n ^ 2 -
        windowed i j ν {unit x, unit x} {leaf n w y, leaf n w y} / relative i j ν n) -
      (windowed i j ν {leaf n w x, leaf n w x} {unit y, unit y} / relative i j ν n -
        windowed i j ν {leaf n w x, leaf n w x} {leaf n w y, leaf n w y}) := by
  let F (p q : Window) := spread i j {p, p} {q, q}
  let r := relative i j ν n
  have hi (p q) : Integrable (F p q) ν.toMeasure :=
    (Duration.continuous_spread _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (s : SpinConfiguration N) :
      difference i j ν n w x s * conj (difference i j ν n w y s) =
      (F (unit x) (unit y) s / ((r ^ 2 : ℝ) : ℂ) - F (unit x) (leaf n w y) s / (r : ℂ)) -
      (F (leaf n w x) (unit y) s / (r : ℂ) - F (leaf n w x) (leaf n w y) s) := by
    simp only [difference, map_sub, map_div₀, Complex.conj_ofReal, F, r, spread,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Complex.ofReal_pow, map_pow]
    ring
  simp only [he]
  rw [integral_sub ?_ ?_,
    integral_sub ((hi _ _).div_const _) ((hi _ _).div_const _),
    integral_sub ((hi _ _).div_const _) (hi _ _)]
  · simp only [integral_div, Complex.sub_re, Complex.div_ofReal_re]
    rfl
  · exact ((hi _ _).div_const _).sub ((hi _ _).div_const _)
  · exact ((hi _ _).div_const _).sub (hi _ _)

theorem slide_leaf (n w : ℕ) (x y : Site) : slide x (leaf n w y) = leaf n w (y + x) := by
  ext z
  simp only [leaf, slide_apply, sub_sub, add_comm x y]

theorem shifted (h : BoundaryState β ν) (i j : Fin N)
    (n w : ℕ) (x y : Site) (P : Window) :
    windowed i j ν {slide x P, slide x P} {leaf n w y, leaf n w y} =
      windowed i j ν {P, P} {leaf n w (y - x), leaf n w (y - x)} := by
  have h1 := Combine.windowed_slide (i := i) (j := j) h.stationary x {P, P}
    {leaf n w (y - x), leaf n w (y - x)}
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, slide_leaf,
    sub_add_cancel] using h1

theorem correlation (h : BoundaryState β ν) (i j : Fin N) (n w : ℕ) (x y : Site) :
    (4 : ℝ) ^ n *
      (∫ s, difference i j ν n w x s * conj (difference i j ν n w y s) ∂ν.toMeasure).re =
    residual i j ν n w (y - x) + cross i j ν n w (y - x) - cross i j ν n w (x - y) := by
  have h1 (u v : Site) := shifted h i j n w u v (unit 0)
  simp only [Combine.slide_unit] at h1
  have h2 := shifted h i j n w x y (leaf n w 0)
  rw [slide_leaf, zero_add] at h2
  have h3 := Duration.windowed_unit i j ν {x, x} {y, y}
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h3
  rw [expand_pair, h1, h2, Far.Settle.windowed_swap {leaf n w x, leaf n w x} {unit y, unit y}, h1 y x]
  have h4 : windowed i j ν {unit x, unit x} {unit y, unit y} = charge i j 2 ν (y - x) :=
    h3.trans (Growth.table_double h.stationary x y)
  rw [h4, residual, second, cross, cross, fourth]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
