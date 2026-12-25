module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Graph
public import Mathlib.Tactic.FieldSimp

/-! The alternating cut bound on a finite ferromagnetic graph in real numbers,
summable/duration.md (3), before division by the partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.Critical.Charge
open MvPolynomial (X)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {N : ℕ+} {i j : Fin N}

theorem graph_bound (h : i ≠ j) (m : Residual i j) (W a : I → ℝ≥0) (o : I) (K l : ℕ)
    (hD : 0 < moment g h (fun _ => 1) (arms W o (K + 1))) :
    (∑ x, (a x : ℝ) * ((moment g h (fun _ => 1)
          (X (Sum.inl x) * (X (Sum.inr x) * arms W o (K + 1))) -
        2 * moment g h (fun τ => τ x m ^ 2) (arms W o (K + 1))) /
          ((K + 1 : ℕ) * moment g h (fun _ => 1) (arms W o (K + 1))))) ^ (2 * l) *
      moment g h (fun _ => 1) (arms W o (K + 1)) ≤
    (K + 1).factorial * (2 * l).factorial *
      moment g h (fun _ => 1) (arms W o (K + 1) * (plus a ^ l * minus a ^ l)) := by
  set D := moment g h (fun _ => 1) (arms W o (K + 1)) with hDd
  set U := moment g h (fun _ => 1) (arms W o (K + 1) * (plus a ^ l * minus a ^ l)) with hU
  have hU₀ : 0 ≤ U := moment_nonneg g h continuous_const (fun _ => zero_le_one) _
  rcases l.eq_zero_or_pos with rfl | hl
  · have he : U = D := by rw [hU, pow_zero, pow_zero, mul_one, mul_one]
    rw [he]
    simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact le_mul_of_one_le_left hD.le (by exact_mod_cast (K + 1).factorial_pos)
  let c := scale i j ^ Fintype.card I
  let f : ℝ≥0∞ := ((K + 1).factorial : ℝ≥0∞)
  let Q := remain g W o K i j
  have hQ : Measurable Q := measurable_remain g W o K i j
  let A := cuts g a (weight W) Q 0 (Pi.single o 1) 1
  let T := cuts g a (weight W) Q 1 (Pi.single o 1) 1
  let P (x : I) := act (mix g (Pi.single x 1) (Pi.single o 1))
    (act (mix g (Pi.single x 1) (weight W)) Q) 1
  have hT : T = ∑ x, (a x : ℝ≥0∞) * P x := rfl
  have hc₀ : c ≠ 0 := pow_ne_zero _ (scale_ne_zero i j)
  have hc₁ : c ≠ ⊤ := ENNReal.pow_ne_top (scale_ne_top i j)
  have hf₀ : f ≠ 0 := Nat.cast_ne_zero.mpr (K + 1).factorial_ne_zero
  have hf₁ : f ≠ ⊤ := ENNReal.natCast_ne_top _
  have hk₀ : ((K + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr K.succ_ne_zero
  have e₁ : ENNReal.ofReal D = c * (f * A) := moment_arms g W a o K h
  have hA₀ : A ≠ 0 := fun hA => by
    rw [hA, mul_zero, mul_zero] at e₁
    exact absurd (ENNReal.ofReal_eq_zero.mp e₁) (not_le.mpr hD)
  have hA₁ : A ≠ ⊤ := fun hA => by
    rw [hA, ENNReal.mul_top hf₀, ENNReal.mul_top hc₀] at e₁
    exact ENNReal.ofReal_ne_top e₁
  have e₂ (x : I) := moment_time g W o K h m x
  have hP (x : I) : P x ≠ ⊤ := fun hx => by
    have he := e₂ x
    change _ = _ + c * (f * (_ * P x)) at he
    rw [hx, ENNReal.mul_top hk₀, ENNReal.mul_top hf₀, ENNReal.mul_top hc₀, add_top] at he
    exact ENNReal.ofReal_ne_top he
  have hT₁ : T ≠ ⊤ := by
    rw [hT]
    exact ENNReal.sum_ne_top.mpr fun x _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hP x)
  have hDr : D = c.toReal * ((K + 1).factorial * A.toReal) := by
    rw [← ENNReal.toReal_ofReal hD.le, e₁, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  have hc : 0 < c.toReal := ENNReal.toReal_pos hc₀ hc₁
  have hA : 0 < A.toReal := ENNReal.toReal_pos hA₀ hA₁
  have hs (x : I) : (moment g h (fun _ => 1)
        (X (Sum.inl x) * (X (Sum.inr x) * arms W o (K + 1))) -
      2 * moment g h (fun τ => τ x m ^ 2) (arms W o (K + 1))) / ((K + 1 : ℕ) * D) =
      (P x).toReal / A.toReal := by
    have hG : Continuous fun τ : I → Transverse i j => τ x m ^ 2 :=
      ((EuclideanSpace.proj m).continuous.comp (continuous_apply x)).pow 2
    have he := congrArg ENNReal.toReal (e₂ x)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hc₁ (ENNReal.mul_ne_top hf₁ (ENNReal.mul_ne_top
        (ENNReal.natCast_ne_top _) (hP x)))), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (moment_nonneg g h continuous_const (fun _ => zero_le_one) _),
      ENNReal.toReal_ofReal (moment_nonneg g h hG (fun _ => sq_nonneg _) _)] at he
    change _ = _ + c.toReal * ((K + 1).factorial * ((K + 1 : ℕ) * (P x).toReal)) at he
    rw [he, add_sub_cancel_left, hDr]
    have hk : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.succ_ne_zero
    have hf : ((K + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K + 1).factorial_ne_zero
    field_simp
  have hsum : (∑ x, (a x : ℝ) * ((P x).toReal / A.toReal)) = (T / A).toReal := by
    rw [ENNReal.toReal_div, hT, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hP x), Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
  simp only [hs, hsum]
  obtain ⟨n, hn⟩ : ∃ n, 2 * l = n + 1 := ⟨2 * l - 1, by omega⟩
  have hj := jensen g a (Pi.single o 1) (weight W) hQ zero_le_one n hA₀ hA₁ hT₁
  rw [← hn] at hj
  have hle : (T / A) ^ (2 * l) * ENNReal.ofReal D ≤
      ((K + 1).factorial * (2 * l).factorial : ℝ≥0∞) * ENNReal.ofReal U :=
    calc
      _ = c * f * ((T / A) ^ (2 * l) * A) := by rw [e₁]; ring
      _ ≤ c * f * ((2 * l).factorial * cuts g a (weight W) Q (2 * l) (Pi.single o 1) 1) :=
        mul_le_mul_right hj _
      _ = f * (2 * l).factorial * (c * cuts g a (weight W) Q (2 * l) (Pi.single o 1) 1) := by ring
      _ ≤ _ := mul_le_mul_right (moment_cuts g W a o K h l) _
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal hU₀, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
