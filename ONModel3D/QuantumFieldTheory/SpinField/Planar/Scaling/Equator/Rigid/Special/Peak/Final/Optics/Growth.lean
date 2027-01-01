module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive polynomial prices can be absorbed by one
exponential estimate. The chosen rate is independent of the
lattice scale and of the exponent of the field cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

def Moderate (f : ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ E ≥ (1:ℝ), 0 ≤ f E ∧ f E ≤ f 1*E^k

namespace Moderate

variable {f g : ℝ → ℝ}

theorem constant {a : ℝ} (ha : 0 ≤ a) : Moderate (fun _ => a) :=
  ⟨0,fun _ _ => ⟨ha,by simp⟩⟩

theorem variable_price : Moderate (fun E => E) :=
  ⟨1,fun _ he => ⟨zero_le_one.trans he,by simp⟩⟩

theorem mul (hf : Moderate f) (hg : Moderate g) :
    Moderate (fun E => f E*g E) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,fun E he => ⟨mul_nonneg (hk E he).1 (hl E he).1,?_⟩⟩
  exact (mul_le_mul (hk E he).2 (hl E he).2 (hl E he).1
    ((hk E he).1.trans (hk E he).2)).trans_eq (by rw [pow_add]; ring)

theorem add (hf : Moderate f) (hg : Moderate g) :
    Moderate (fun E => f E+g E) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,fun E he => ⟨add_nonneg (hk E he).1 (hl E he).1,?_⟩⟩
  rw [add_mul]
  exact (add_le_add (hk E he).2 (hl E he).2).trans
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (Nat.le_add_right ..))
      (hk 1 le_rfl).1) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (Nat.le_add_left ..))
      (hl 1 le_rfl).1))

theorem pow (hf : Moderate f) (m : ℕ) : Moderate (fun E => f E^m) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k*m,fun E he => ⟨pow_nonneg (hk E he).1 m,?_⟩⟩
  exact (pow_le_pow_left₀ (hk E he).1 (hk E he).2 m).trans_eq (by rw [mul_pow,pow_mul])

theorem control (hf : Moderate f) :
    ∃ K ≥ (1:ℝ), ∀ m ≥ (0:ℝ), f (exp m) ≤ K * exp (K*m) := by
  obtain ⟨k,hk⟩ := hf
  let K := max (max 1 (f 1)) (k:ℝ)
  have hp : 1 ≤ K := (le_max_left ..).trans (le_max_left ..)
  refine ⟨K,hp,fun m hm => (hk _ (one_le_exp hm)).2.trans ?_⟩
  rw [← exp_natCast_mul]
  exact mul_le_mul ((le_max_right ..).trans (le_max_left ..))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) hm))
    (exp_pos _).le (zero_le_one.trans hp)

end Moderate

def budget (B E : ℝ) :=
  variation B E + slopeCost B E * charge + payment B E * charge + 2*E*(5*E)

theorem polynomial (hb : 1 ≤ B) : Moderate (budget B) := by
  have hc := zero_le_one.trans charge_one
  have hp := zero_le_one.trans hb
  unfold budget slopeCost payment variation amplitude cost
  repeat' first
    | exact Moderate.variable_price
    | exact Moderate.constant hc
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
