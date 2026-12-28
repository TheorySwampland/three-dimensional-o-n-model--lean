module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Uniform

/-! # Realizing a multivariate fit by bounded products of magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

def Realizes (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (n : ℕ)
    (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (W : Window ν C m (6*r)), ∃ P : Poly r, Fits ν n P ∧
    ∀ σ, P.eval σ = MvPolynomial.eval (W.signal σ) p

theorem represent (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C)
    (p : MvPolynomial (Fin m) ℝ) : ∃ n, Realizes ν C n p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n,hn⟩ := exists_nat_gt |a|
    refine ⟨n+1, fun r _ _ => ⟨scalar r a, fits_scalar (by omega)
      (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))), fun σ => ?_⟩⟩
    rw [eval_scalar, MvPolynomial.eval_C]
  | add p q hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨n+l, fun r hr W => ?_⟩
    obtain ⟨P,hP,hP'⟩ := hn r hr W
    obtain ⟨Q,hQ,hQ'⟩ := hl r hr W
    refine ⟨join P Q, fits_join hP hQ, fun σ => ?_⟩
    rw [eval_join, hP', hQ', map_add]
  | mul_X p i hp =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := exists_nat_gt C
    refine ⟨n+l+1, fun r hr W => ?_⟩
    obtain ⟨P,hP,hP'⟩ := hn r hr W
    refine ⟨times W i P, fits_times W hν hr hC i (weaken hP (Nat.le_add_right n l))
      (hl.le.trans (Nat.cast_le.mpr (Nat.le_add_left l n))), fun σ => ?_⟩
    rw [eval_times, hP', map_mul, MvPolynomial.eval_X]

theorem eventually_realizes (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C)
    (p : MvPolynomial (Fin m) ℝ) : ∀ᶠ n in atTop, Realizes ν C n p := by
  obtain ⟨n, hn⟩ := represent hν hC p
  filter_upwards [eventually_ge_atTop n] with l hl r hr W
  obtain ⟨P,hP,hP'⟩ := hn r hr W
  exact ⟨P,weaken hP hl,hP'⟩

theorem bounded (P : Poly r) : IsBoundedObservable P.eval :=
  .of_continuous (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetProd _ fun _ _ => Signal.continuous_field _ _ _))

theorem eventual_fit (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C) (m : ℕ)
    {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (r : ℕ), 0 < r → ∀ (W : Window ν C m (6*r))
      (q : (Fin m → ℝ) → ℝ), Report.Test q 1 → ∃ P : Poly r, Fits ν n P ∧
        (∫ σ, |W.value noise q σ - P.eval σ|^2 ∂ν.toMeasure) ≤ δ^2 := by
  have ha : 0 < Signal.rate (27*C^2) / 2 := half_pos (Signal.rate_pos _)
  have he : 0 < δ / (1 + (m:ℝ)*2) := by positivity
  filter_upwards [Displacement.Approximation.uniform_fit hn ha he
    (Realizes (m := m) ν C) (eventually_realizes hν hC)] with n h r hr W q hq
  obtain ⟨p,hp,he'⟩ := h q hq
  obtain ⟨P,hP,hP'⟩ := hp r hr W
  have ht := W.value_test noise hq
  have hb : IsBoundedObservable (W.value noise q) := ⟨ht.1,1,ht.2⟩
  refine ⟨P,hP,weighted_square W hν hC (by omega) (hb.sub (bounded P)) (fun σ => ?_)⟩
  rw [Pi.sub_apply, hP']
  exact he' (W.signal σ)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
