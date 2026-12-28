module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant.Bound
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Propagation through a finite sequence of annuli

The intermediate kernels and densities may differ from one step to
the next. Only their pointwise bounds and masses are common.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant

open MeasureTheory
open scoped BigOperators

open Matrix Real

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {k n : ℕ}
    {p : ℕ → X → ℝ} {K : ℕ → X → X → ℝ} {B D : Fin k → ℝ} {C : ℝ}
    {F G : Fin k → X → ℝ}

theorem continuous_evolve (F : X → ℝ) (hF : Continuous F)
    (hp : ∀ i < n, Continuous (p i))
    (hK : ∀ i < n, Continuous (Function.uncurry (K i))) :
    Continuous (evolve ν p K F n) := by
  induction n with
  | zero => exact hF
  | succ j ih =>
    have he := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hK i (Nat.lt_succ_of_lt hi))
    let L (y x : X) := evolve ν p K F j x * K j x y * p j x
    have hl : Continuous (Function.uncurry L) :=
      ((he.comp continuous_snd).mul
        ((hK j (Nat.lt_succ_self j)).comp (continuous_snd.prodMk continuous_fst))).mul
          ((hp j (Nat.lt_succ_self j)).comp continuous_snd)
    have h := continuous_parametric_integral_of_continuous (μ := ν) hl isCompact_univ
    rw [Measure.restrict_univ] at h
    rw [evolve]
    exact h

def size (k : ℕ) : ℝ := (√(exp 1))^k * √(k.factorial : ℝ)

def gain (k : ℕ) (C : ℝ) : ℝ :=
  ((√(exp 1) * C^2)^k / √(k.factorial : ℝ))

theorem size_nonneg (k : ℕ) : 0 ≤ size k := by unfold size; positivity

theorem gain_nonneg (k : ℕ) (C : ℝ) : 0 ≤ gain k C := by unfold gain; positivity

private theorem gain_eq (A C : ℝ) (k : ℕ) :
    A * (C^k * size k) * C^k / k.factorial = A * gain k C := by
  have ht : (k.factorial : ℝ) ≠ 0 := by positivity
  have hs : √(k.factorial : ℝ) ≠ 0 := by positivity
  have he : √(k.factorial : ℝ)^2 = (k.factorial : ℝ) :=
    Real.sq_sqrt (by positivity)
  unfold size gain
  rw [mul_pow, pow_right_comm C 2]
  field_simp
  ring_nf
  rw [he]

theorem pair_cost (A D C T : ℝ) (k : ℕ) :
    A * size k * T * (D * size k) * C^k / k.factorial = (exp 1 * C)^k * A * D * T := by
  have ht : (k.factorial : ℝ) ≠ 0 := by positivity
  have hs : size k ^ 2 = (exp 1)^k * k.factorial := by
    unfold size
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (by positivity)]
  rw [mul_pow, div_eq_iff ht]
  linear_combination (A * D * T * C^k) * hs

theorem det_evolve_le (hC : 0 ≤ C)
    (hp : ∀ i < n, Continuous (p i)) (hp0 : ∀ i < n, ∀ x, 0 ≤ p i x)
    (hm : ∀ i < n, (∫ x, p i x ∂ν) ≤ C)
    (hK : ∀ i < n, Continuous (Function.uncurry (K i)))
    (hu : ∀ i < n, ∀ x y, |K i x y| ≤ C)
    (hF : ∀ i, Continuous (F i)) (hB : ∀ i, 0 ≤ B i) (hf : ∀ i x, |F i x| ≤ B i) :
    ∀ y : Fin k → X, |(sample (fun i => evolve ν p K (F i) n) y).det| ≤
      (∏ i, B i) * size k * gain k C ^ n := by
  induction n with
  | zero =>
    intro y
    rw [pow_zero, mul_one]
    simp only [evolve]
    exact det_le (M := sample F y) hB fun i j => hf i (y j)
  | succ t ih =>
    intro y
    let E (i : Fin k) := evolve ν p K (F i) t
    let A (j : Fin k) (x : X) := K t x (y j)
    have hb := Nat.lt_succ_self t
    have hp' : ∀ i < t, Continuous (p i) := fun i hi => hp i (Nat.lt_succ_of_lt hi)
    have hk' : ∀ i < t, Continuous (Function.uncurry (K i)) :=
      fun i hi => hK i (Nat.lt_succ_of_lt hi)
    have he (i : Fin k) : Continuous (E i) := continuous_evolve _ (hF i) hp' hk'
    have ha (j : Fin k) : Continuous (A j) :=
      (hK t hb).comp (continuous_id.prodMk continuous_const)
    have hE : ∀ x, |(sample E x).det| ≤ (∏ i, B i) * size k * gain k C ^ t :=
      ih hp' (fun i hi => hp0 i (Nat.lt_succ_of_lt hi))
        (fun i hi => hm i (Nat.lt_succ_of_lt hi)) hk'
        (fun i hi => hu i (Nat.lt_succ_of_lt hi))
    have hA (x : Fin k → X) : |(sample A x).det| ≤ C^k * size k := by
      simpa only [Fin.prod_const, size] using det_le (M := sample A x)
        (B := fun _ => C) (fun _ => hC) (fun j i => hu t hb (x i) (y j))
    have hv : 0 ≤ (∏ i, B i) * size k := mul_nonneg (Finset.prod_nonneg (fun i _ => hB i)) (size_nonneg k)
    change |(kernel ν (p t) E A).det| ≤ _
    refine (kernel_le (mul_nonneg hv (pow_nonneg (gain_nonneg _ _) _))
      (mul_nonneg (pow_nonneg hC _) (size_nonneg k)) (hp t hb) (hp0 t hb) (hm t hb)
      he ha hE hA).trans_eq ?_
    rw [gain_eq, pow_succ, ← mul_assoc _ _ (gain k C)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant
end
