module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Pass a uniform bound on forward differences to a quadratic remainder
estimate at any two lattice positions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter Set
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι} {a : ι → ℝ} {B : ℕ → ℝ}
    {f : ℕ → ι → ℤ → ℝ}

private theorem segment {g : ℤ → ℝ} {c : ℝ} {i j : ℤ} (hij : i ≤ j)
    (h : ∀ z ∈ Icc i j, |g (z+1) - g z| ≤ c) :
    |g j - g i| ≤ ((j:ℝ)-i)*c := by
  suffices ∀ k, i ≤ k → k ≤ j → |g k - g i| ≤ ((k:ℝ)-i)*c from this j hij le_rfl
  refine Int.leInduction (m := i) (by simp) ?_
  intro k hk ih hkj
  refine (abs_sub_le _ (g k) _).trans ?_
  refine (add_le_add (h k ⟨hk, by omega⟩) (ih (by omega))).trans_eq ?_
  push_cast
  ring

private theorem segment_abs {g : ℤ → ℝ} {c : ℝ} {i j : ℤ}
    (h : ∀ z ∈ uIcc i j, |g (z+1) - g z| ≤ c) :
    |g j - g i| ≤ |(j:ℝ)-i| * c := by
  rcases le_total i j with hij|hji
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hij))]
    rw [uIcc_of_le hij] at h
    exact segment hij h
  rw [abs_sub_comm,abs_sub_comm (j:ℝ),abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hji))]
  rw [uIcc_of_ge hji] at h
  exact segment hji h

private theorem linear {g d : ℤ → ℝ} {h c : ℝ} (hh : 0 < h)
    (hd : ∀ i, g (i+1) - g i = h * d i) (hc : ∀ i, |d i| ≤ c) (i j : ℤ) :
    |g j - g i| ≤ |h*j-h*i| * c := by
  rw [← mul_sub,abs_mul,abs_of_pos hh,mul_comm h, mul_assoc]
  refine segment_abs fun z _ => ?_
  rw [hd,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (hc _) hh.le

private theorem quadratic {g d e : ℤ → ℝ} {h c : ℝ} (hh : 0 < h)
    (hd : ∀ i, g (i+1) - g i = h * d i)
    (he : ∀ i, d (i+1) - d i = h * e i) (hc : ∀ i, |e i| ≤ c) (i j : ℤ) :
    |g j - g i - (h*j-h*i)*d i| ≤ |h*j-h*i|^2*c := by
  let F (k : ℤ) := g k - (h*k-h*i)*d i
  have h₀ : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have h₁ (z : ℤ) (hz : z ∈ uIcc i j) : |h*z-h*i| ≤ |h*j-h*i| := by
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases mem_uIcc.mp hz with hz|hz
    · have h₁ : (i:ℝ) ≤ z := by exact_mod_cast hz.1
      have h₂ : (z:ℝ) ≤ j := by exact_mod_cast hz.2
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (sub_le_sub_right h₂ _).trans (le_abs_self _)
    have h₁ : (j:ℝ) ≤ z := by exact_mod_cast hz.1
    have h₂ : (z:ℝ) ≤ i := by exact_mod_cast hz.2
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂),abs_sub_comm (j:ℝ)]
    exact (sub_le_sub_left h₁ _).trans (le_abs_self _)
  have h₂ (z : ℤ) (hz : z ∈ uIcc i j) :
      |F (z+1) - F z| ≤ h * (|h*j-h*i| * c) := by
    have hF : F (z+1) - F z = h * (d z - d i) := by
      unfold F
      push_cast
      linear_combination hd z
    rw [hF,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((linear hh he hc i z).trans
      (mul_le_mul_of_nonneg_right (h₁ z hz) h₀)) hh.le
  rw [show g j - g i - (h*j-h*i)*d i = F j - F i by unfold F; ring]
  refine (segment_abs h₂).trans_eq ?_
  have hmul : |(j:ℝ)-i| * h = |h*j-h*i| := by
    rw [← mul_sub,abs_mul,abs_of_pos hh,mul_comm]
  rw [← mul_assoc,hmul,sq,mul_assoc]

/-- The difference identities need only hold eventually at each fixed order. -/
structure Difference (U : Ultrafilter ι) (a : ι → ℝ) (f : ℕ → ι → ℤ → ℝ)
    (B : ℕ → ℝ) : Prop where
  pos : ∀ᶠ i in (U : Filter ι), 0 < a i
  small : Tendsto a (U : Filter ι) (𝓝 0)
  step : ∀ n, ∀ᶠ i in (U : Filter ι), ∀ k,
    f n i (k+1) - f n i k = a i * f (n+1) i k
  bound : ∀ n, ∀ᶠ i in (U : Filter ι), ∀ k, |f n i k| ≤ B n

namespace Difference

theorem rounding (h : Difference U a f B) (t : ℝ) :
    ∃ r : ι → ℤ, Tendsto (fun i => a i * r i) (U : Filter ι) (𝓝 t) := by
  refine ⟨fun i => ⌊t / a i⌋, ?_⟩
  have ht := (tendsto_const_nhds (x := t)).sub h.small
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [h.pos] with i hi
    have := (div_lt_iff₀ hi).mp (Int.lt_floor_add_one (t / a i))
    linarith
  filter_upwards [h.pos] with i hi
  rw [mul_comm]
  exact (le_div_iff₀ hi).mp (Int.floor_le _)

theorem first (h : Difference U a f B) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ (k l : ℤ),
      |f n i l - f n i k| ≤ |a i*l-a i*k| * B (n+1) := by
  filter_upwards [h.pos,h.step n,h.bound (n+1)] with i hi he hb
  exact linear hi he hb

theorem second (h : Difference U a f B) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∀ (k l : ℤ),
      |f n i l - f n i k - (a i*l-a i*k)*f (n+1) i k| ≤ |a i*l-a i*k|^2*B (n+2) := by
  filter_upwards [h.pos,h.step n,h.step (n+1),h.bound (n+2)] with i hi he hd hb
  exact quadratic hi he hd hb

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
