module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Null

/-! The correlation of two conjugate copies of a doubled label is the planar two-point
function, also at coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped ComplexConjugate

variable {f : Fin N → ℝ}

theorem look_neg (i : Fin N) (f : Fin N → ℝ) (y : Site) (σ : SpinConfiguration N) :
    look (null i (-f)) y σ = conj (look (null i f) y σ) := by
  simp only [look, map_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = i <;> simp [null, ha]

def doublePair (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f : Fin N → ℝ)
    (x y : Site) : ℝ :=
  (∫ σ, look (null i f) x σ ^ 2 * conj (look (null i f) y σ ^ 2) ∂ν.toMeasure).re

theorem doublePair_read (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin N → ℝ) (x y : Site) :
    doublePair i ν f x y =
      (Circle.read ν (fun k => null i (![f, -f] k)) ![x, y] {0, 1} {0, 1}).re := by
  rw [doublePair, Circle.read]
  simp only [prod_pair (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one,
    look_neg, map_pow, ← sq, mul_pow]

theorem doublePair_planar (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∑ a ∈ univ.erase i, f a ^ 2 = 1) (x y : Site) :
    doublePair i ν f x y =
      (∫ σ, coord i j (σ x) ^ 2 * conj (coord i j (σ y) ^ 2) ∂ν.toMeasure).re := by
  let g := direction j true
  have hg : ∑ a ∈ univ.erase i, g a ^ 2 = 1 := direction_unit hij _
  have hu {e : Fin N → ℝ} (he : ∑ a ∈ univ.erase i, e a ^ 2 = 1) :
      ∀ l ∈ ({0, 1} : Finset (Fin 2)), ∑ a ∈ univ.erase i, (![e, -e] l) a ^ 2 = 1 := by
    intro l _
    fin_cases l <;> simpa using he
  have hs {e : Fin N → ℝ} (he : ∑ a ∈ univ.erase i, e a ^ 2 = 1) :
      skew i (![e, -e] 0) (![e, -e] 1) = 2 := by
    simp only [skew, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, mul_neg,
      sum_neg_distrib, ← sq, he]
    norm_num
  have h1 := read_two h hij ![x, y] (by decide : (0 : Fin 2) ≠ 1) (hu hf) (hu hg)
  rw [hs hg, hs hf, ← doublePair_read, ← doublePair_read] at h1
  have h2 : doublePair i ν f x y = doublePair i ν g x y :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ^ 2 ≠ 0) h1
  rw [h2, doublePair]
  simp only [g, look_direction hij, Chain.signed, ite_true]

theorem doublePair_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hF : Chain.IsFree i j ν) (L : ℕ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ f : Fin N → ℝ,
      (∑ a ∈ univ.erase i, f a ^ 2 = 1) → ∀ x ∈ box (L * R), ∀ y ∈ box (L * R),
        doublePair i ν f x y / double i j ν R ^ 2 ≤ C * Chain.siteLoss (L * R) x y ^ 2 := by
  obtain ⟨M, hm, he⟩ := Chain.mark_near h hij (by norm_num : (0 : ℝ) ≤ 5 / 4) 2
  obtain ⟨A, R₀, ha, hA⟩ := Chain.toll_loss h hij hF (hF.regular h hij)
  refine ⟨M * A ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R hR hR1 f hf x hx y hy
  let d := max 1 (radius (x - y))
  let marks : Fin 2 → Chain.Mark := ![⟨true, true, x⟩, ⟨true, false, y⟩]
  have hd : 1 ≤ d := le_max_left _ _
  have hd' : d ≤ 4 * (L * R) := by
    have h1 := Growth.radius_add x (-y)
    rw [Growth.radius_neg, ← sub_eq_add_neg] at h1
    have h2 := radius_le.mpr hx
    have h3 := radius_le.mpr hy
    have h4 : 1 ≤ L * R := Nat.mul_pos hL hR1
    unfold d
    omega
  have h1 := he marks (fun _ => d) (fun _ => hd) fun k l hkl => by
    fin_cases k <;> fin_cases l <;>
      simp [marks, d, Growth.radius_comm y x] at hkl ⊢
  simp only [Fin.prod_univ_two, marks, Matrix.cons_val_zero, Matrix.cons_val_one,
    Chain.Mark.value, Chain.signed, ite_true, Bool.false_eq_true, ite_false, ← sq] at h1
  have h2 := hA L R d true hL hR hd hd'
  rw [Chain.unit, ite_eq_left rfl] at h2
  have h3 : 0 ≤ Chain.toll i j ν (5 / 4) true d := ((Growth.profile h hij).envelope_pos hd).le
  have h4 := (Growth.profile h hij).double_pos R
  rw [doublePair_planar h hij hf]
  refine (div_le_div_of_nonneg_right ((le_abs_self _).trans h1) (by positivity)).trans ?_
  rw [mul_div_assoc, ← div_pow, mul_assoc M, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) hm.le

theorem doubleWindow_square (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (L R : ℕ)
    (f : Fin N → ℝ) (w : Site → ℝ) :
    ∫ σ, ‖doubleWindow i j ν L R f w σ‖ ^ 2 ∂ν.toMeasure =
      ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), (w x * w y) *
        (doublePair i ν f x y / double i j ν R ^ 2 / (R : ℝ) ^ 6) := by
  let F (x y : Site) (σ : SpinConfiguration N) :=
    look (null i f) x σ ^ 2 * conj (look (null i f) y σ ^ 2)
  let r (x y : Site) : ℝ := w x / (R : ℝ) ^ 3 * (w y / (R : ℝ) ^ 3)
  have he (σ : SpinConfiguration N) : ‖doubleWindow i j ν L R f w σ‖ ^ 2 =
      (∑ x ∈ box (L * R), ∑ y ∈ box (L * R), (r x y : ℂ) * F x y σ).re /
        double i j ν R ^ 2 := by
    rw [doubleWindow, norm_div, div_pow, Complex.norm_real,
      Real.norm_of_nonneg ((Growth.profile h hij).double_pos R).le]
    refine congrArg (· / _) ?_
    have h1 (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1, map_sum, sum_mul]
    refine congrArg Complex.re (sum_congr rfl fun x _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [r, F, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hi (x y : Site) : Integrable (fun σ => (r x y : ℂ) * F x y σ) ν.toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have hc (a : Site) : Continuous fun σ : SpinConfiguration N => look (null i f) a σ ^ 2 :=
      (continuous_look _ _).pow 2
    exact continuous_const.mul ((hc x).mul (hc y).star)
  have hi' (x) := integrable_finsetSum (box (L * R)) fun y _ => hi x y
  have hr : (∫ σ, (∑ x ∈ box (L * R), ∑ y ∈ box (L * R), (r x y : ℂ) * F x y σ).re ∂ν.toMeasure) =
      (∫ σ, ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), (r x y : ℂ) * F x y σ ∂ν.toMeasure).re :=
    integral_re (integrable_finsetSum _ fun x _ => hi' x)
  simp only [he]
  rw [integral_div, hr,
    integral_finsetSum _ fun x _ => hi' x, Complex.re_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y, Complex.re_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, Complex.re_ofReal_mul, doublePair]
  unfold F r
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
