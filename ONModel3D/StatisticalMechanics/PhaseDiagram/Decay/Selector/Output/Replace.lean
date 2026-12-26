module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input

/-! The mean square of the error is the weighted displacement sum. The
outer probability costs the inverse volume of the box. The two mixed terms
give the same weighted sum by exchange of the two sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Far.Constant (gap2 leaf_window)
open Ratio.Far (seed seed_nonneg)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {ε : ℝ}

theorem integral_square (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (a : Site → ℝ) {f : Site → SpinConfiguration N → ℂ} (hf : ∀ x, Continuous (f x)) :
    (∫ s, ‖∑ x ∈ B, (a x : ℂ) * f x s‖ ^ 2 ∂ν.toMeasure) =
      ∑ x ∈ B, ∑ y ∈ B, a x * a y * (∫ s, f x s * conj (f y s) ∂ν.toMeasure).re := by
  have h1 (s : SpinConfiguration N) : ‖∑ x ∈ B, (a x : ℂ) * f x s‖ ^ 2 =
      ∑ x ∈ B, ∑ y ∈ B, a x * a y * (f x s * conj (f y s)).re := by
    have h2 (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h2, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hi (x y) : Integrable (fun s => f x s * conj (f y s)) ν.toMeasure :=
    ((hf x).mul (Complex.continuous_conj.comp (hf y))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (x y) : Integrable (fun s => a x * a y * (f x s * conj (f y s)).re) ν.toMeasure :=
    (hi x y).re.const_mul _
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    hj x y]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hj x y]
  exact sum_congr rfl fun y _ => by
    rw [integral_const_mul]
    exact congrArg _ (integral_re (hi x y))

theorem gap_sum (h : BoundaryState β ν) (i j : Fin N) (n w : ℕ) :
    (4 : ℝ) ^ n * (∫ s, ‖gap2 i j n w (relative i j ν n) s‖ ^ 2 ∂ν.toMeasure) =
      avg (2 ^ n) (fun x => avg (2 ^ n) (fun y => residual i j ν n w (y - x))) := by
  let B := box (2 ^ n)
  let a := seed (2 ^ n)
  have h1 (s : SpinConfiguration N) : gap2 i j n w (relative i j ν n) s =
      ∑ x ∈ B, (a x : ℂ) * difference i j ν n w x s := by
    simp only [gap2, B, a, difference, Duration.window_unit]
  have h2 : ∑ x ∈ B, ∑ y ∈ B, a x * a y * cross i j ν n w (x - y) =
      ∑ x ∈ B, ∑ y ∈ B, a x * a y * cross i j ν n w (y - x) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (a y)]
  simp only [h1]
  rw [integral_square ν B a (fun x => continuous_difference _ _ x)]
  simp only [mul_sum]
  have h4 (x y) : (4 : ℝ) ^ n * (a x * a y *
      (∫ s, difference i j ν n w x s * conj (difference i j ν n w y s) ∂ν.toMeasure).re) =
      a x * (a y * residual i j ν n w (y - x)) +
        a x * a y * cross i j ν n w (y - x) - a x * a y * cross i j ν n w (x - y) := by
    rw [mul_left_comm, correlation h]
    ring
  simp only [h4, sum_sub_distrib, sum_add_distrib, h2, add_sub_cancel_right]
  simp only [avg, mul_sum]
  rfl

theorem avg_residual {f : Site → ℝ} {R : ℕ} (hR : 0 < R)
    (hs : ∑ z ∈ box (2 * R), max 0 (f z) ≤ (R : ℝ) ^ 3 * (ε / 64)) :
    avg R (fun x => avg R (fun y => f (y - x))) ≤ ε := by
  refine avg_le_const fun x hx => ?_
  have h0 (z : Site) : 0 ≤ max 0 (f z) := le_max_left _ _
  refine (avg_le (g := fun y => max 0 (f (y - x))) fun _ _ => le_max_right _ _).trans ?_
  refine (avg_bound hR (fun _ => h0 _)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Far.sum_translate _ h0 hx).trans hs)
    (by positivity : 0 ≤ 64 / (R : ℝ) ^ 3)).trans_eq ?_
  field_simp

theorem replace (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Backward.Double.Setting i j ν) (hf : Chain.IsFree i j ν)
    (he : Exhausted i j ν) (hu : Steady i j ν) (hm : Smooth i j ν) : Far.Replace i j ν := by
  intro ε hε
  obtain ⟨W, hW, hw⟩ := residual_sum hN h hij hq hs hf he hu hm (ε := ε / 64) (by positivity)
  refine ⟨W, hW, fun w hw' => ?_⟩
  filter_upwards [hw w hw'] with n hn
  simp only [← leaf_window]
  rw [le_div_iff₀' (by positivity)]
  have h1 := gap_sum h i j n w
  refine h1.trans_le (avg_residual (Nat.two_pow_pos n) ?_)
  rwa [Nat.cast_pow, Nat.cast_ofNat]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
