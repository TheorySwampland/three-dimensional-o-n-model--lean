module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeAxis
public import Mathlib.Algebra.Polynomial.Eval.Degree
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Selection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Orthogonality of the circular harmonic to lower powers of one
coordinate on the unit sphere, sphere.md, line 80. Multiplication by
the real coordinate shifts the angular frequency by one in either direction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open scoped ComplexConjugate
open QuantumFieldTheory.SpinField.Critical (planeRotation)
open QuantumFieldTheory.SpinField.Critical.AngularCharge (coord_rotation)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical.Charge.Multi (moment_unbalanced)

variable {N : ℕ+} {i j : Fin N}

theorem integral_coord_unbalanced (hij : i ≠ j) {l m : ℕ} (hlm : l ≠ m) :
    (∫ s : Spin N, coord i j s ^ l * conj (coord i j s) ^ m ∂sphereLaw N) = 0 := by
  let turn (a : Circle) := rotateSpin (planeRotation hij (-(a : ℂ).arg))
  have hm (a : Circle) : MeasurePreserving (turn a) (sphereLaw N) (sphereLaw N) :=
    rotateSpin_measurePreserving _
  have he (a : Circle) (s : Spin N) : coord i j (turn a s) = (a : ℂ) * coord i j s := by
    dsimp only [turn]
    rw [coord_rotation, neg_neg, ← Circle.coe_exp, Circle.exp_arg]
  exact moment_unbalanced hlm (turn := fun a => turn a) hm
    ((continuous_coord i j).pow l) (continuous_coord i j).star
    (fun a s => by rw [he, mul_pow]) (fun a s => by simp only [he, map_mul])

private theorem continuous_spin_coord (i : Fin N) : Continuous (fun s : Spin N => s.val i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal

private theorem integral_mixed_zero (hij : i ≠ j) {l m n : ℕ} (hl : m + n < l) :
    (∫ s : Spin N, (s.val i : ℂ) ^ n * (coord i j s ^ l * conj (coord i j s) ^ m)
      ∂sphereLaw N) = 0 := by
  let f (l m n : ℕ) (s : Spin N) :=
    (s.val i : ℂ) ^ n * (coord i j s ^ l * conj (coord i j s) ^ m)
  have hi (l m n : ℕ) : Integrable (f l m n) (sphereLaw N) :=
    (((Complex.continuous_ofReal.comp (continuous_spin_coord i)).pow n).mul
      (((continuous_coord i j).pow l).mul ((continuous_coord i j).star.pow m))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ s, f l m n s ∂sphereLaw N) = 0
  induction n generalizing l m with
  | zero =>
    simpa only [f, pow_zero, one_mul] using integral_coord_unbalanced hij (l := l) (m := m)
      (by omega)
  | succ n ih =>
    have he (s : Spin N) :
        2 * f l m (n+1) s = f (l+1) m n s + f l (m+1) n s := by
      have hx : 2 * (s.val i : ℂ) = coord i j s + conj (coord i j s) := by
        rw [Complex.add_conj]
        simp [coord]
      dsimp only [f]
      rw [pow_succ, pow_succ (coord i j s), pow_succ (conj (coord i j s))]
      calc
        _ = (s.val i : ℂ) ^ n * (coord i j s ^ l * conj (coord i j s) ^ m) *
            (2 * (s.val i : ℂ)) := by ring
        _ = _ := by rw [hx]; ring
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [mul_zero, ← integral_const_mul]
    simp only [he]
    rw [integral_add (hi (l+1) m n) (hi l (m+1) n), ih (by omega), ih (by omega), add_zero]

theorem integral_coord_pow_mul_pow (hij : i ≠ j) {l n : ℕ} (hn : n < l) :
    (∫ s : Spin N, (coord i j s ^ l).re * (s.val i) ^ n ∂sphereLaw N) = 0 := by
  have hi : Integrable (fun s : Spin N => (s.val i : ℂ) ^ n * coord i j s ^ l) (sphereLaw N) :=
    (((Complex.continuous_ofReal.comp (continuous_spin_coord i)).pow n).mul
      ((continuous_coord i j).pow l)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ s : Spin N, (s.val i : ℂ) ^ n * coord i j s ^ l ∂sphereLaw N) = 0 := by
    simpa only [pow_zero, mul_one] using integral_mixed_zero hij (m := 0) (l := l) (n := n)
      (by omega)
  have he (s : Spin N) : (coord i j s ^ l).re * (s.val i) ^ n =
      ((s.val i : ℂ) ^ n * coord i j s ^ l).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
  simp only [he]
  refine (Complex.reCLM.integral_comp_comm hi).trans ?_
  rw [hz, map_zero]

theorem integral_coord_pow_mul_polynomial (hij : i ≠ j) {l : ℕ} (Q : Polynomial ℝ)
    (hQ : Q.natDegree < l) :
    (∫ s : Spin N, (((s.val i : ℂ) + Complex.I * (s.val j : ℂ)) ^ l).re *
      Q.eval (s.val i) ∂sphereLaw N) = 0 := by
  let g (n : ℕ) (s : Spin N) := (coord i j s ^ l).re * (s.val i) ^ n
  have hc (n : ℕ) : Continuous (g n) :=
    (Complex.continuous_re.comp ((continuous_coord i j).pow l)).mul ((continuous_spin_coord i).pow n)
  have he (s : Spin N) : (coord i j s ^ l).re * Q.eval (s.val i) =
      ∑ n ∈ Finset.range (Q.natDegree + 1), Q.coeff n * g n s := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
  change (∫ s : Spin N, (coord i j s ^ l).re * Q.eval (s.val i) ∂sphereLaw N) = 0
  simp only [he]
  rw [integral_finsetSum _ (fun n _ =>
    ((hc n).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hnl := (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans_lt hQ
  rw [integral_const_mul, show (∫ s, g n s ∂sphereLaw N) = 0 from
    integral_coord_pow_mul_pow hij hnl, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
