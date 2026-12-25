module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Expand

/-! Powers of the averaged squares of a family of magnetic windows. All windows
may be arbitrary, including single-site labels. Read a table with a prescribed
number of squares of each sign, expanding one square at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (spread spread_cons windowed_re continuous_spread two)
open Constant (mild spread_left continuous_mild)

variable {B : Finset Site} {v : Site → ℝ} {f : Site → Window} {U W : Window}
  {P M : Multiset Window}

/-- The complex average of the squares of the windows. -/
def mark (i j : Fin N) (B : Finset Site) (v : Site → ℝ) (f : Site → Window)
    (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ B, (v x : ℂ) * window i j (f x) σ ^ 2

theorem continuous_mark (B : Finset Site) (v : Site → ℝ) (f : Site → Window) :
    Continuous (mark (N := N) i j B v f) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul ((continuous_window i j (f x)).pow 2)

theorem mark_re (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (σ : SpinConfiguration N) :
    (mark i j B v f σ).re = mild i j B v f σ := by
  simp only [mark, Complex.re_sum, Complex.re_ofReal_mul, mild]

/-- The signed table with `p` positive and `n` negative marks. -/
def entry (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (v : Site → ℝ) (f : Site → Window) (P M : Multiset Window) (p n : ℕ) : ℝ :=
  ∫ σ, (mark i j B v f σ ^ p * conj (mark i j B v f σ) ^ n * spread i j P M σ).re ∂ν.toMeasure

theorem entry_zero (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (P M : Multiset Window) :
    entry i j ν B v f P M 0 0 = windowed i j ν P M := by
  simp only [entry, pow_zero, one_mul, windowed_re]

theorem entry_integrable (P M : Multiset Window) (p n : ℕ) :
    Integrable (fun σ => (mark i j B v f σ ^ p * conj (mark i j B v f σ) ^ n *
      spread i j P M σ).re) ν.toMeasure :=
  (Complex.continuous_re.comp ((((continuous_mark _ _ _).pow p).mul
    ((Complex.continuous_conj.comp (continuous_mark _ _ _)).pow n)).mul
      (continuous_spread i j P M))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem entry_left (P M : Multiset Window) (p n : ℕ) :
    entry i j ν B v f P M (p + 1) n =
      ∑ x ∈ B, v x * entry i j ν B v f (f x ::ₘ f x ::ₘ P) M p n := by
  simp only [entry, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (entry_integrable _ _ _ _).const_mul _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have e : mark i j B v f σ ^ (p + 1) * conj (mark i j B v f σ) ^ n * spread i j P M σ =
      ∑ x ∈ B, (v x : ℂ) * (mark i j B v f σ ^ p * conj (mark i j B v f σ) ^ n *
        spread i j (f x ::ₘ f x ::ₘ P) M σ) := by
    rw [pow_succ']
    nth_rewrite 1 [mark]
    rw [sum_mul, sum_mul, sum_mul]
    exact sum_congr rfl fun x _ => by rw [spread_left, spread_left]; ring
  simp only [e, Complex.re_sum, Complex.re_ofReal_mul]

theorem entry_right (P M : Multiset Window) (p n : ℕ) :
    entry i j ν B v f P M p (n + 1) =
      ∑ x ∈ B, v x * entry i j ν B v f P (f x ::ₘ f x ::ₘ M) p n := by
  simp only [entry, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (entry_integrable _ _ _ _).const_mul _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have e : mark i j B v f σ ^ p * conj (mark i j B v f σ) ^ (n + 1) * spread i j P M σ =
      ∑ x ∈ B, (v x : ℂ) * (mark i j B v f σ ^ p * conj (mark i j B v f σ) ^ n *
        spread i j P (f x ::ₘ f x ::ₘ M) σ) := by
    rw [pow_succ']
    nth_rewrite 2 [mark]
    rw [map_sum, sum_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => by
      rw [spread_cons, spread_cons, map_mul, Complex.conj_ofReal, map_pow]; ring
  simp only [e, Complex.re_sum, Complex.re_ofReal_mul]

theorem entry_vanish (h : BoundaryState β ν) (hij : i ≠ j) {p n : ℕ}
    (hne : P.card + 2 * p ≠ M.card + 2 * n) : entry i j ν B v f P M p n = 0 := by
  induction n generalizing M with
  | succ n ih =>
    rw [entry_right]
    exact sum_eq_zero fun x _ => by rw [ih (by simp; omega), mul_zero]
  | zero =>
    induction p generalizing P with
    | succ p ih =>
      rw [entry_left]
      exact sum_eq_zero fun x _ => by rw [ih (by simp; omega), mul_zero]
    | zero =>
      rw [entry_zero]
      exact Duration.windowed_unbalanced h hij (by simpa using hne)

theorem entry_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hv : ∀ x ∈ B, 0 ≤ v x)
    (hf : ∀ x ∈ B, 0 ≤ f x) (hP : ∀ g ∈ P, 0 ≤ g) (hM : ∀ g ∈ M, 0 ≤ g) (p n : ℕ) :
    0 ≤ entry i j ν B v f P M p n := by
  induction n generalizing M with
  | succ n ih =>
    rw [entry_right]
    refine sum_nonneg fun x hx => mul_nonneg (hv x hx) (ih ?_)
    simpa [hf x hx] using hM
  | zero =>
    induction p generalizing P with
    | succ p ih =>
      rw [entry_left]
      refine sum_nonneg fun x hx => mul_nonneg (hv x hx) (ih ?_)
      simpa [hf x hx] using hP
    | zero =>
      rw [entry_zero]
      exact Duration.windowed_nonneg h hij hP hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
