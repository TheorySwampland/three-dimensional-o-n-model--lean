module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Read

/-! The null directions of the charge and its conjugate, and the powers of the
charge in an exponential source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

/-- The null direction of the charge. -/
def ray (i j : Fin N) : Fin N → ℂ := Pi.single i 1 + Pi.single j Complex.I

/-- The conjugate null direction. -/
def bar (i j : Fin N) : Fin N → ℂ := Pi.single i 1 + Pi.single j (-Complex.I)

section Direction

variable {i j : Fin N}

theorem dot_pair (z w z' w' : ℂ) (hij : i ≠ j) :
    dot (Pi.single i z + Pi.single j w : Fin N → ℂ) (Pi.single i z' + Pi.single j w') =
      z * z' + w * w' := by
  have h (c : Fin N) : (Pi.single i z + Pi.single j w : Fin N → ℂ) c *
      (Pi.single i z' + Pi.single j w' : Fin N → ℂ) c =
      (if c = i then z * z' else 0) + if c = j then w * w' else 0 := by
    by_cases h1 : c = i
    · subst h1; simp [hij]
    · by_cases h2 : c = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [dot, Finset.sum_congr rfl fun c _ => h c, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

theorem dot_single (z w y : ℂ) (hij : i ≠ j) :
    dot (Pi.single i z + Pi.single j w : Fin N → ℂ) (Pi.single i y) = z * y := by
  have h := dot_pair (i := i) (j := j) z w y 0 hij
  simpa using h

theorem dot_ray (hij : i ≠ j) : dot (ray i j) (ray i j) = 0 := by
  rw [ray, dot_pair _ _ _ _ hij]; simp

theorem dot_bar (hij : i ≠ j) : dot (bar i j) (bar i j) = 0 := by
  rw [bar, dot_pair _ _ _ _ hij]; simp

theorem dot_ray_bar (hij : i ≠ j) : dot (ray i j) (bar i j) = 2 := by
  rw [ray, bar, dot_pair _ _ _ _ hij, mul_neg, Complex.I_mul_I]; norm_num

omit [DecidableEq I] in
theorem lin_ray (φ : I → ℝ) (σ : I → Spin N) :
    lin φ (ray i j) (fun x => (σ x).val) = ∑ x, (φ x : ℂ) * coord i j (σ x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ray, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
    ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, coord]
  ring

omit [DecidableEq I] in
theorem lin_bar (φ : I → ℝ) (σ : I → Spin N) :
    lin φ (bar i j) (fun x => (σ x).val) = conj (∑ x, (φ x : ℂ) * coord i j (σ x)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bar, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
    ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, coord, map_mul,
    map_add, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem sum_pt (x : I) (h : I → ℂ) : ∑ y, ((pt x y : ℝ) : ℂ) * h y = h x := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) (fun y _ hy => by simp [pt, hy])]
  simp [pt]

theorem sum_within (S : Finset I) (f : I → ℝ) (h : I → ℂ) :
    ∑ y, ((within S f y : ℝ) : ℂ) * h y = ∑ y ∈ S, (f y : ℂ) * h y := by
  simp only [within, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end Direction

variable (hN : 2 ≤ N.val) (g : Bridge.Graph I E) {i j : Fin N}

/-- A power of the charge in the field. -/
theorem state_ray (φ ψ : I → ℝ) (w : Fin N → ℂ) (F : I → ℝ) (H : Fin N → ℂ) {α : ℂ}
    (hij : i ≠ j) (hα : 1 / 2 * dot (ray i j) H = α) (l : ℕ) :
    state g φ ψ F (ray i j) w H l 0 hN =
      α ^ l • (link g φ F ^ l).val (field g F H hN) := by
  induction l with
  | zero =>
    rw [field_eq, pow_zero, pow_zero, one_smul]
    rfl
  | succ l ih =>
    rw [state_succ, dot_ray hij, hα, ih]
    simp only [mul_zero, zero_smul, zero_add, Nat.cast_zero, zero_mul, add_zero]
    rw [LinearMap.map_smul, smul_smul, ← pow_succ', pow_succ' (link g φ F)]
    rfl

theorem ray_along (hij : i ≠ j) (t : ℝ) :
    1 / 2 * dot (ray i j) (along i t) = ((t / √2 : ℝ) : ℂ) := by
  have h : √2 / 2 = 1 / √2 := by
    rw [div_eq_div_iff two_ne_zero (by positivity), Real.mul_self_sqrt zero_le_two, one_mul]
  rw [ray, along, dot_single _ _ _ hij, one_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_one_div t, ← h]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
