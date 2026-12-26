module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Moment
import Mathlib.Tactic

/-! Polynomial interpolation from nonnegative windows to real windows.
Along a real line the squared field and the tested extra pair are quadratic. The
same interpolation coefficients apply pointwise, under the integral and to the
continuum answer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

/-- A real quadratic polynomial along a line of windows. -/
def Quad (f : ℝ → ℝ) : Prop := ∃ a b c : ℝ, ∀ t, f t = a + b * t + c * t ^ 2

namespace Quad

variable {F G : ℝ → ℝ}

theorem polynomial (h : Quad F) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 2 ∧ ∀ t, q.eval t = F t := by
  obtain ⟨a,b,c,he⟩ := h
  open Polynomial in
    refine ⟨C a + C b * Polynomial.X + C c * Polynomial.X ^ 2, ?_, fun t => by simp [he]⟩
  refine Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (by simp) ?_) ?_
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

theorem const (a : ℝ) : Quad fun _ => a := ⟨a, 0, 0, by simp⟩

theorem mul (h : Quad F) (r : ℝ) : Quad fun t => r * F t := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨r*a, r*b, r*c, fun t => by dsimp only; rw [he]; ring⟩

theorem norm (z w : ℂ) : Quad fun t : ℝ => ‖z + t * w‖ ^ 2 := by
  refine ⟨‖z‖ ^ 2, 2 * (z * conj w).re, ‖w‖ ^ 2, fun t => ?_⟩
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    map_mul, Complex.conj_ofReal, mul_left_comm z, Complex.re_ofReal_mul]
  ring

theorem tensor (D z w : ℂ) : Quad fun t : ℝ => (D * conj ((z + t * w) ^ 2)).re := by
  refine ⟨(D * conj (z ^ 2)).re, (D * conj (2*z*w)).re, (D * conj (w ^ 2)).re, fun t => ?_⟩
  have he : D * conj ((z + t * w) ^ 2) =
      D * conj (z ^ 2) + D * conj (2*z*w) * t + D * conj (w ^ 2) * ((t ^ 2 : ℝ) : ℂ) := by
    simp only [map_pow, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  dsimp only
  rw [he, Complex.add_re, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]

end Quad

/-- The value at `-1` expressed by the values at the prescribed nonnegative nodes. -/
def Interpolates (p : ℕ) (F : ℝ → ℝ) : Prop :=
  F (-1) = ∑ k ∈ Finset.range (2 + p * 2 + 1),
    F k * (Lagrange.basis (Finset.range (2 + p * 2 + 1)) (Nat.cast : ℕ → ℝ) k).eval (-1)

namespace Interpolates

variable {F G : ℝ → ℝ}

theorem quad (p : ℕ) (hF : Quad F) (hG : Quad G) : Interpolates p fun t => F t * G t ^ p := by
  obtain ⟨f, hf, ef⟩ := hF.polynomial
  obtain ⟨g, hg, eg⟩ := hG.polynomial
  let s := Finset.range (2 + p * 2 + 1)
  have hd : (f * g ^ p).degree < (s.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have hn : (f * g ^ p).natDegree ≤ 2 + p * 2 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hg)))
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hn
  have h := congrArg (Polynomial.eval (-1)) (Lagrange.eq_interpolate
    (v := (Nat.cast : ℕ → ℝ)) (Nat.cast_injective.injOn) hd)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, ef, eg] at h
  exact h

theorem mul (h : Interpolates p F) (a : ℝ) : Interpolates p fun t => a * F t := by
  unfold Interpolates at *
  dsimp only
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℝ → Ω → ℝ}
    (h : ∀ x, Interpolates p (fun t => F t x)) (hi : ∀ t, Integrable (F t) μ) :
    Interpolates p fun t => ∫ x, F t x ∂μ := by
  unfold Interpolates at *
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun k _ => (hi _).mul_const _]
  exact integral_congr_ae (.of_forall h)

theorem limit {f : ℕ → ℝ → ℝ} (hf : ∀ n, Interpolates p (f n)) (hF : Interpolates p F)
    (ht : ∀ t, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t))) :
    Tendsto (fun n => f n (-1)) atTop (𝓝 (F (-1))) := by
  unfold Interpolates at hf hF
  simp only [hf, hF]
  exact tendsto_finsetSum _ fun k _ => (ht _ (Nat.cast_nonneg k)).mul_const _

end Interpolates

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
