module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Core

/-! The bound of the masses in a positive field, plateau/tilted.md (2) with (5), from
the first two moments of the combinations of the two null coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {a t : ℝ}

theorem wheel_sum {A : Type*} (T : Finset A) (θ : ℂ) (F : A → C(I → Spin N, ℂ)) :
    wheel u v J i k S f t θ (∑ m ∈ T, F m) = ∑ m ∈ T, wheel u v J i k S f t θ (F m) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [wheel, cmean]
  | insert b T hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, wheel_add, ih]

omit [Fintype I] in
theorem mix_square (α : ℝ) (x y : I) : mix (N := N) i j α x y ^ 2 =
    ((α : ℂ) ^ 2) • (lin i j Complex.I x * lin i j Complex.I x) +
      ((2 * α : ℂ) • (lin i j Complex.I x * lin i j (-Complex.I) y) +
        lin i j (-Complex.I) y * lin i j (-Complex.I) y) := by
  ext σ
  simp only [mix, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, smul_eq_mul]
  ring

/-- The eighth powers as a polynomial in the weight of the first coordinate. -/
theorem mix_power (θ : ℂ) (α : ℝ) (x y : I) : wheel u v J i k S f t θ (mix i j α x y ^ 8) =
    (∑ m ∈ Finset.range 9, Polynomial.C ((Nat.choose 8 m : ℂ) * wheel u v J i k S f t θ
      (lin i j Complex.I x ^ m * lin i j (-Complex.I) y ^ (8 - m))) * Polynomial.X ^ m).eval
        (α : ℂ) := by
  have he : mix (N := N) i j α x y ^ 8 = ∑ m ∈ Finset.range 9, ((α : ℂ) ^ m * Nat.choose 8 m) •
      (lin i j Complex.I x ^ m * lin i j (-Complex.I) y ^ (8 - m)) := by
    rw [mix, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    ext σ
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
      smul_eq_mul, mul_pow, ContinuousMap.natCast_apply]
    ring
  rw [he, wheel_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [wheel_smul, Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

section Moment

variable (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include hij hik hjk

theorem field_one (θ ε : ℂ) (z : I) : wheel u v J i k S f t θ (lin i j ε z) =
    Complex.cos θ * (load u v J i j (field S f t) (field S f t) [dot z] [] : ℂ) := by
  have h := wheel_load (u := u) (v := v) (J := J) i j k S f t [dot z] []
    (F := lin i j Complex.I z) fun σ => by simp [labels, ← coord_eq, lin, comp, coord]
  rw [moment_one hij hik hjk, Complex.cos_zero, one_mul] at h
  rw [moment_one hij hik hjk, h]
  congr 1
  exact Complex.ext rfl (by simpa using wheel_im i k S f t (F := comp i z) fun σ => by simp [comp])

theorem field_two (θ : ℂ) {ε ε' : ℂ} (z z' : I) :
    wheel u v J i k S f t θ (lin i j ε z * lin i j ε' z') =
      Complex.cos θ ^ 2 *
        (load u v J i j (field S f t) (field S f t) [dot z, dot z'] [] : ℂ) +
      ((1 + ε * ε') / 2) *
        ((load u v J i j (field S f t) (field S f t) [dot z] [dot z'] : ℂ) -
          (load u v J i j (field S f t) (field S f t) [dot z, dot z'] [] : ℂ)) := by
  have h1 := wheel_load (u := u) (v := v) (J := J) i j k S f t [dot z, dot z'] []
    (F := lin i j Complex.I z * lin i j Complex.I z') fun σ => by
      simp [labels, ← coord_eq, lin, comp, coord]
  have h2 := wheel_load (u := u) (v := v) (J := J) i j k S f t [dot z] [dot z']
    (F := lin i j Complex.I z * lin i j (-Complex.I) z') fun σ => by
      simp [labels, ← coord_eq, lin, comp, coord]
  have ha := wheel_im (u := u) (v := v) (J := J) i k S f t (F := comp i z * comp i z')
    fun σ => by simp [comp]
  have hb := wheel_im (u := u) (v := v) (J := J) i k S f t (F := comp j z * comp j z')
    fun σ => by simp [comp]
  rw [moment_two hij hik hjk, Complex.cos_zero, Complex.sin_zero] at h1 h2
  rw [moment_two hij hik hjk, h1, h2]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, wheel u v J i k S f t 0 (comp i z * comp i z') = A :=
    ⟨_, Complex.ext rfl (by simpa using ha)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, wheel u v J i k S f t 0 (comp j z * comp j z') = B :=
    ⟨_, Complex.ext rfl (by simpa using hb)⟩
  rw [hA, hB]
  have e1 : ((1 : ℂ) ^ 2 * A + (0 ^ 2 + Complex.I * Complex.I) * B).re = A - B := by
    rw [Complex.I_mul_I]; simp; ring
  have e2 : ((1 : ℂ) ^ 2 * A + (0 ^ 2 + Complex.I * -Complex.I) * B).re = A + B := by
    rw [mul_neg, Complex.I_mul_I]; simp
  rw [e1, e2]
  push_cast
  linear_combination (B : ℂ) * Complex.sin_sq_add_cos_sq θ

end Moment

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
