module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Uniform

/-!
# Bounded-complexity magnetic words for all noisy tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Expansion

open Filter Fold Displacement.Approximation

variable {m n : ℕ} {C : ℝ}

def evaluate (W : Window ν C m r) (p : Poly m) : Observable :=
  fun σ => MvPolynomial.eval (W.signal σ) p

def admits (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (n : ℕ)
    (p : Poly m) : Prop :=
  ∀ (r : ℕ) (W : Window ν C m r), evaluate W p ∈ polynomial ν n r

theorem defined (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ)
    (p : Poly m) : ∃ n, admits ν C n p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n,hn⟩ := exists_nat_gt |a|
    refine ⟨n+1, fun r W => ?_⟩
    have he : evaluate W (MvPolynomial.C a) = fun _ => a := by
      ext σ
      simp only [evaluate, MvPolynomial.eval_C]
    rw [he]
    exact const (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))) (by omega)
  | add p q hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := hq
    refine ⟨n+l, fun r W => ?_⟩
    have he : evaluate W (p + q) = evaluate W p + evaluate W q :=
      funext fun _ => map_add _ _ _
    rw [he]
    exact add (hn r W) (hl r W)
  | mul_X p i hp =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨l,hl⟩ := exists_nat_gt C
    refine ⟨n+l+1, fun r W => ?_⟩
    have he : evaluate W (p * MvPolynomial.X i) =
        evaluate W p * (fun σ => W.signal σ i) := by
      ext σ
      simp only [evaluate, map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    rw [he]
    exact mul_signal (mono (hn r W) (Nat.le_add_right n l)) W i
      (hl.le.trans (Nat.cast_le.mpr (by omega)))

theorem eventually_admits (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ)
    (p : Poly m) : ∀ᶠ n in atTop, admits ν C n p := by
  obtain ⟨n,hn⟩ := defined ν C p
  filter_upwards [eventually_ge_atTop n] with l hl r W
  exact mono (hn r W) hl

theorem eventually_fit (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ)
    (m : ℕ) {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (r : ℕ) (W : Window ν C m r) (q : Values m → ℝ), Gap.Report.Test q 1 →
      ∃ Y ∈ polynomial ν n r, ∀ σ,
        |W.value noise q σ - Y σ| ≤ ε * Real.exp (a * ‖W.signal σ‖ ^ 2) := by
  filter_upwards [uniform_fit hn ha he (admits (m := m) ν C) (eventually_admits ν C)]
    with n h r W q hq
  obtain ⟨p,hp,he'⟩ := h q hq
  exact ⟨evaluate W p, hp r W, fun σ => he' (W.signal σ)⟩

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
