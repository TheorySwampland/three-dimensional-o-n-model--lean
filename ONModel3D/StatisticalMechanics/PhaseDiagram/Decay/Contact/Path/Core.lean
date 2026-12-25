module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Positive

/-! The fourth moment in the source of amplitude `a` is a combination with positive
coefficients of the masses of prescribed chains, plateau/tilted.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

/-- A power of a null direction in the field. -/
theorem state_null (hN : 2 ≤ N.val) (g : Bridge.Graph I E) (φ ψ F : I → ℝ) (z w H : Fin N → ℂ)
    {α : ℂ} (hz : dot z z = 0) (hα : 1 / 2 * dot z H = α) (l : ℕ) :
    state g φ ψ F z w H l 0 hN = ((α • link g φ F) ^ l).val (field g F H hN) := by
  induction l with
  | zero =>
    rw [field_eq, pow_zero]
    rfl
  | succ l ih =>
    rw [state_succ, hz, hα, ih]
    simp only [mul_zero, zero_smul, zero_add, Nat.cast_zero, zero_mul, add_zero]
    rw [pow_succ']
    rfl

/-- The product of chains of two powers of the charge at `x` and of its conjugate at `y`. -/
def moments (g : Bridge.Graph I E) (F : I → ℝ) (α : ℂ) (x y : I) : ℕ → ℕ → chains g
  | 0, l => (α • link g (pt y) F) ^ l
  | k + 1, l => (l : ℂ) • (link g (pt x) (pt y) * moments g F α x y k (l - 1)) +
      α • (link g (pt x) F * moments g F α x y k l)

theorem state_moments (hN : 2 ≤ N.val) (g : Bridge.Graph I E) (F : I → ℝ) {i j : Fin N}
    (hij : i ≠ j) {H : Fin N → ℂ} {α : ℂ} (h1 : 1 / 2 * dot (ray i j) H = α)
    (h2 : 1 / 2 * dot (bar i j) H = α) (x y : I) (k l : ℕ) :
    state g (pt x) (pt y) F (ray i j) (bar i j) H k l hN =
      (moments g F α x y k l).val (field g F H hN) := by
  induction k generalizing l with
  | zero =>
    rw [moments, ← state_null hN g (pt y) (pt x) F (bar i j) (ray i j) H (dot_bar hij) h2 l]
    exact Subtype.ext (funext fun q => by rw [state, state]; simp only [tab, mono_swap])
  | succ k ih =>
    rw [state_succ, dot_ray hij, dot_ray_bar hij, h1, ih, ih]
    have h3 : (1 / 2 * (l : ℂ) * 2) = l := by ring
    simp only [mul_zero, zero_smul, zero_add, h3]
    rfl

theorem moments_four (g : Bridge.Graph I E) (F : I → ℝ) (α : ℂ) (x y : I) :
    let d := link g (pt x) (pt y)
    let a := link g (pt x) F
    let b := link g (pt y) F
    moments g F α x y 4 4 = (24 : ℂ) • d ^ 4 + (96 * α ^ 2) • (d ^ 3 * a ^ 1 * b ^ 1) +
      (72 * α ^ 4) • (d ^ 2 * a ^ 2 * b ^ 2) + (16 * α ^ 6) • (d ^ 1 * a ^ 3 * b ^ 3) +
      α ^ 8 • (a ^ 4 * b ^ 4) := by
  intro d a b
  simp only [moments, Nat.reduceSub, Algebra.smul_def, map_mul, map_pow,
    map_natCast, map_ofNat]
  push_cast
  ring

/-- The direction of the source of amplitude `a`. -/
def tilt (i k : Fin N) (a t : ℝ) : Fin N → ℂ :=
  Pi.single i ((√2 : ℂ) * a) + Pi.single k ((√2 : ℂ) * slope a t)

theorem slope_sq (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) : slope a t ^ 2 = (t : ℂ) ^ 2 - (a : ℂ) ^ 2 := by
  unfold slope
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
    push_cast; ring
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [not_le.mp h])]
    push_cast; ring

theorem dot_tilt {i k : Fin N} (hik : i ≠ k) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    dot (tilt i k a t) (tilt i k a t) = dot (along i t) (along i t) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have h := dot_along i t
  have h3 : dot (along i t) (along i t) = 2 * (t : ℂ) ^ 2 := by
    push_cast at h
    linear_combination 4 * h
  rw [tilt, dot_pair _ _ _ _ hik, h3]
  linear_combination ((a : ℂ) ^ 2 + slope a t ^ 2) * h2 + 2 * slope_sq a t ha ht

theorem dot_three {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w z y : ℂ) :
    dot (Pi.single i 1 + Pi.single j w : Fin N → ℂ) (Pi.single i z + Pi.single k y) = z := by
  have h (c : Fin N) : (Pi.single i 1 + Pi.single j w : Fin N → ℂ) c *
      (Pi.single i z + Pi.single k y : Fin N → ℂ) c = if c = i then z else 0 := by
    by_cases h1 : c = i
    · subst h1; simp [hij, hik]
    · by_cases h2 : c = j
      · subst h2; simp [h1, hjk]
      · simp [h1, h2]
  rw [dot, Finset.sum_congr rfl fun c _ => h c, Finset.sum_ite_eq']
  simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
