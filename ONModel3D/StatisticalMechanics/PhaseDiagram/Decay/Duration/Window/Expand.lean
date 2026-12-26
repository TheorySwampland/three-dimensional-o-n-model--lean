module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Null

/-! The lattice expansion of a product of windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n : ℕ}

/-- Tables of labels in a lattice box. -/
def tables (L R : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Finset (V → Site) :=
  Fintype.piFinset (fun _ : V => box (L * R))

theorem expand_window (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin n → Fin N → ℝ) (w : Fin n → Site → ℝ) (σ : SpinConfiguration N) :
    (∏ l, doubleWindow i j ν L R (f l) (w l) σ) =
      ∑ x ∈ tables L R (Fin n),
        (((∏ l, w l (x l)) * ((1 / (R : ℝ) ^ 3) ^ n / double i j ν R ^ n) : ℝ) : ℂ) *
          ((∏ l, look (null i (f l)) (x l) σ) * ∏ l, look (null i (f l)) (x l) σ) := by
  simp only [doubleWindow, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_univ_sum, sum_div, tables]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_pow, ← Complex.ofReal_prod, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin]
  push_cast
  ring

theorem window_product_eq (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin n → Fin N → ℝ) (w : Fin n → Site → ℝ) :
    (∫ σ, ∏ l, doubleWindow i j ν L R (f l) (w l) σ ∂ν.toMeasure).re =
      ∑ x ∈ tables L R (Fin n), (∏ l, w l (x l)) *
        ((1 / (R : ℝ) ^ 3) ^ n * Circle.word i j ν R f x univ univ) := by
  simp only [expand_window]
  rw [integral_finsetSum _ ?_, Complex.re_sum]
  swap
  · intro x _
    exact (continuous_const.mul (continuous_looks (fun k => null i (f k)) x univ univ)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, Complex.re_ofReal_mul, Circle.word, Finset.sdiff_self, card_empty,
    pow_zero, one_mul, card_univ, Fintype.card_fin, Circle.read]
  ring

theorem doubleWindow_sum {ι : Type} (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin N → ℝ) (T : Finset ι) (b : ι → ℝ) (w : ι → Site → ℝ)
    (σ : SpinConfiguration N) :
    doubleWindow i j ν L R f (fun x => ∑ t ∈ T, b t * w t x) σ =
      ∑ t ∈ T, (b t : ℂ) * doubleWindow i j ν L R f (w t) σ := by
  simp only [doubleWindow, ← mul_div_assoc, ← sum_div]
  refine congrArg (· / _) ?_
  simp only [sum_div, Complex.ofReal_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
