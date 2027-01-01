module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Keep the gain from small input mass and a time discount
simultaneously by using the two independent prediction bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset MeasureTheory Reference NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Reverse (normAt normAt_nonneg normAt_mono lift clipped_contract mass)
open Real (exp)
open Meet.Green (discount discount_pos)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M i d k s l n t j o : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    {κ a ε γ B C D P c ω : ℝ} {ν : ProbabilityMeasure Ω}
    {F : Reverse.Row A s} {G : ℕ → Reverse.Row A s}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

def base (d t : ℕ) (C c P : ℝ) := (1+C)*overhead d (t+1) c*5^d+P

theorem base_pos (hC : 0 ≤ C) (hP : 0 < P) (c : ℝ) (d t : ℕ) : 0 < base d t C c P := by
  have := overhead_pos d (t+1) c
  unfold base
  positivity

theorem trade (hB : 0 ≤ B) (hD : 0 ≤ D) (ha : 0 < a)
    {G X : ℝ} (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hg : X ≤ D*G*(1+((2*N+i+4:ℕ):ℝ))^d*(a^(t+1)*B))
    (hp : X ≤ P*D*(1+(N:ℝ))^(d+1)*exp (-(ω*i))*B) :
    X ≤ D*(G*5^d+P)*(1+(N:ℝ))^(d+1)*(1+(i:ℝ))^d*exp (-(decay ω t*i))*(a^t*B) := by
  have hN : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hi : 1 ≤ 1+(i:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine interpolate ha hB (by positivity) ?_ ?_
  · have h₀ : 1+((2*N+i+4:ℕ):ℝ) ≤ 5*(1+(N:ℝ))*(1+(i:ℝ)) := by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) N,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) i)]
    refine hg.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ d) (by positivity)).trans ?_)
      (by positivity))
    rw [mul_pow,mul_pow]
    calc
      _ = D*(G*5^d)*(1+(N:ℝ))^d*(1+(i:ℝ))^d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) hD)
        (pow_le_pow_right₀ hN (Nat.le_succ _)) (by positivity) (by positivity)) (by positivity)
  refine hp.trans ?_
  calc
    _ = D*P*(1+(N:ℝ))^(d+1)*(1:ℝ)*(exp (-(ω*i))*B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) hD) (by positivity))
      (one_le_pow₀ hi) zero_le_one (by positivity)) (by positivity)

private theorem push_discount (hγ : 0 ≤ γ) (ω : ℝ) (i j o : ℕ) :
    discount γ (((j+i:ℕ):ℤ)-o)*exp (-(ω*i)) ≤
      discount γ (j-o)*exp (-((ω-γ)*i)) := by
  rw [discount,discount,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he : (((((j+i:ℕ):ℤ)-o).natAbs):ℝ) ≤ ((j:ℤ)-o).natAbs+(i:ℝ) := by
    exact_mod_cast (show (((j+i:ℕ):ℤ)-o).natAbs ≤ ((j:ℤ)-o).natAbs+i by omega)
  linarith only [mul_le_mul_of_nonneg_left he hγ]

theorem roll (hB : 0 ≤ B) (hD : 0 ≤ D) (ha : 0 < a) (hγ : 0 ≤ γ)
    {X : ℕ → ℝ} (he : γ < ω)
    (h : ∀ i < n, |X i| ≤ D*discount γ (((j+i:ℕ):ℤ)-o)*(1+(i:ℝ))^d*exp (-(ω*i))*(a^t*B)) :
    |∑ i ∈ range n, X i| ≤ D*discount γ (j-o)*mass d (ω-γ)*(a^t*B) := by
  have hd := discount_pos γ (j-o)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Reverse.mass_bound (sub_pos.mpr he) d (range n)) (by positivity))
    (by positivity)))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => (h i (mem_range.mp hi)).trans ?_
  have hp := mul_le_mul_of_nonneg_left (push_discount hγ ω i j o)
    (show 0 ≤ D*(1+i)^d*(a^t*B) by positivity)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
