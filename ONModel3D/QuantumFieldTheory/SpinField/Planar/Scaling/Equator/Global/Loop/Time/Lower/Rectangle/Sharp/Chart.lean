module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Lift
import Mathlib.Tactic.Ring

/-! Bounded interpolants on a horizontal strip give both time orders with
a common exponential sample error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp

open Filter

theorem interpolated {ι : Type*} {V : Filter ι} {R : ι → ℝ} {u B H C γ : ℝ} {S : ι → ℤ → ℂ}
    (hR : Tendsto R V atTop) (hu : |u| < H) (hγ : 0 < γ)
    (h : ∀ᶠ i in V, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊(1 / 2) * R i⌋₊ →
        ‖f (((j : ℝ) * (R i)⁻¹ : ℝ) : ℂ) - S i j‖ ≤ C * Real.exp (-γ * R i)) :
    Crossing.Interpolated V R 1 u S := by
  classical
  let P (i : ι) (f : ℂ → ℂ) :=
    Differentiable ℂ f ∧ (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ B) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊(1 / 2) * R i⌋₊ →
        ‖f (((j : ℝ) * (R i)⁻¹ : ℝ) : ℂ) - S i j‖ ≤ C * Real.exp (-γ * R i)
  let F (i : ι) : ℂ → ℂ := if hi : ∃ f, P i f then hi.choose else fun _ => 0
  have hF : ∀ᶠ i in V, P i (F i) := h.mono fun i hi => by
    change ∃ f, P i f at hi
    simpa only [F, dite_eq_left hi] using hi.choose_spec
  have herror : ∀ᶠ i in V, C * Real.exp (-γ * R i) ≤ Real.exp (-(γ / 2) * R i) := by
    have ht := Real.tendsto_exp_atTop.comp (hR.const_mul_atTop (half_pos hγ))
    filter_upwards [ht.eventually_ge_atTop C] with i hi
    calc
      _ ≤ Real.exp ((γ / 2) * R i) * Real.exp (-γ * R i) :=
        mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨1 / 2, H, F, half_pos one_pos, half_le_self zero_le_one, hu,
    hF.mono (fun i hi => hi.1.differentiableOn), ?_, ?_, ?_⟩
  · intro ε hε
    have ht := Real.tendsto_exp_atTop.comp (hR.const_mul_atTop hε)
    filter_upwards [hF, ht.eventually_ge_atTop B] with i hi hb z hz
    exact (hi.2.1 z hz.2.2).trans hb
  · refine ⟨γ / 2, half_pos hγ, ?_⟩
    filter_upwards [hF, herror] with i hi he j hj hjR
    have hj0 : (j : ℤ) ≠ 0 := by omega
    have hs := hi.2.2 (j : ℤ) hj0 (by simpa only [Int.natAbs_natCast] using Nat.le_floor hjR)
    simpa only [Int.cast_natCast] using hs.trans he
  · refine ⟨γ / 2, half_pos hγ, ?_⟩
    filter_upwards [hF, herror] with i hi he j hj hjR
    have hj0 : -(j : ℤ) ≠ 0 := by omega
    have hs := hi.2.2 (-(j : ℤ)) hj0
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Nat.le_floor hjR)
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, Complex.ofReal_neg] using hs.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp
end
