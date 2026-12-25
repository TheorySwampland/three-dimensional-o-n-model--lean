module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Moment.Entry

/-! Charge conservation keeps exactly one term of the binomial expansion.
In particular the coefficient of the second power is one fourth. -/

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

/-- The negative labels contain both equal pairs and the balanced copies. -/
def tail (U W : Window) (k : ℕ) : Multiset Window :=
  W ::ₘ W ::ₘ Multiset.replicate (k + 2) U

theorem field_eq (U W : Window) (k : ℕ) (σ : SpinConfiguration N) :
    field i j U W k σ = (spread i j (Multiset.replicate k U) (tail U W k) σ).re := by
  have h : spread i j (Multiset.replicate k U) (tail U W k) σ =
      conj (window i j W σ ^ 2 * window i j U σ ^ 2) * (((‖window i j U σ‖ ^ 2) ^ k : ℝ) : ℂ) := by
    simp only [spread, tail, Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
      Multiset.prod_replicate, map_mul, map_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, pow_add]
    ring
  rw [h, Complex.re_mul_ofReal, Complex.conj_re, field]

theorem binomial (U W : Window) (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (k d : ℕ) :
    weigh i j ν U W k (fun σ => mild i j B v f σ ^ d) =
      ∑ p ∈ range (d + 1), (d.choose p : ℝ) / 2 ^ d *
        entry i j ν B v f (Multiset.replicate k U) (tail U W k) p (d - p) := by
  let P := Multiset.replicate k U
  let M := tail U W k
  have hi (p : ℕ) := (entry_integrable (i := i) (j := j) (ν := ν) (B := B) (v := v) (f := f)
    P M p (d - p)).const_mul ((d.choose p : ℝ) / 2 ^ d)
  simp only [weigh, entry, ← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => hi p]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let z := mark i j B v f σ
  let s := spread i j P M σ
  have e : (((z.re ^ d : ℝ) : ℂ) * s) = ∑ p ∈ range (d + 1),
      (((d.choose p : ℝ) / 2 ^ d : ℝ) : ℂ) * (z ^ p * conj z ^ (d - p) * s) := by
    rw [Complex.ofReal_pow, Complex.re_eq_add_conj, div_pow, add_pow, sum_div, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    push_cast
    ring
  dsimp only
  rw [field_eq, ← mark_re, mul_comm, ← Complex.re_ofReal_mul]
  change _ = ∑ p ∈ range (d + 1), (d.choose p : ℝ) / 2 ^ d * (z ^ p * conj z ^ (d - p) * s).re
  rw [e, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.re_ofReal_mul _ _

theorem weigh_even (h : BoundaryState β ν) (hij : i ≠ j)
    (U W : Window) (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (k l : ℕ) :
    weigh i j ν U W k (fun σ => mild i j B v f σ ^ (2 * l + 2)) =
      ((2 * l + 2).choose (l + 2) : ℝ) / 2 ^ (2 * l + 2) *
        entry i j ν B v f (Multiset.replicate k U) (tail U W k) (l + 2) l := by
  rw [binomial, sum_eq_single_of_mem (l + 2) (mem_range.mpr (by omega)),
    show 2 * l + 2 - (l + 2) = l by omega]
  intro p hp hne
  rw [entry_vanish h hij, mul_zero]
  simp only [tail, Multiset.card_cons, Multiset.card_replicate]
  have := mem_range.mp hp
  omega

theorem weigh_square (h : BoundaryState β ν) (hij : i ≠ j)
    (U W : Window) (B : Finset Site) (v : Site → ℝ) (f : Site → Window) (k : ℕ) :
    weigh i j ν U W k (fun σ => mild i j B v f σ ^ 2) =
      1 / 4 * ∑ x ∈ B, ∑ y ∈ B, v x * v y * windowed i j ν
        (f x ::ₘ f x ::ₘ f y ::ₘ f y ::ₘ Multiset.replicate k U) (tail U W k) := by
  rw [weigh_even h hij U W B v f k 0]
  norm_num only [mul_zero, zero_add, Nat.choose_self, Nat.cast_one]
  rw [entry_left]
  congr 1
  rw [sum_comm (s := B) (t := B)]
  refine sum_congr rfl fun x _ => ?_
  rw [entry_left, mul_sum]
  exact sum_congr rfl fun y _ => by rw [entry_zero]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
