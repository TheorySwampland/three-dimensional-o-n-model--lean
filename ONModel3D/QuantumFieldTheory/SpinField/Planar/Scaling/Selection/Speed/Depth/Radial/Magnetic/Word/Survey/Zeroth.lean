module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cost

/-! Recover both pointwise zeroth-order bounds from the same panel
comparison used for the coefficient estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open WordJet (Direction testNorm)
open PowerSeries
open Profile (base unitSeries gauge test)
open Meet.Mixing (mean)
open Density (mass)
variable [MeasurableSpace A]
    {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Expansion σ A X) (s : σ) (n : ℤ)
    (p q : Letters A) (x : X) (k d : ℕ)
local notation "V" => sites K Y w
local notation "G" => Profile.test U s n
local notation "Q" => base ∘ G
local notation "P" => mean p V
local notation "T" => panel K Y m w


variable {B L c z : ℝ} {J : ℕ}

def allowance (B L : ℝ) := 4 * B * (1+L)

theorem enough (hB : 1 ≤ B) (hL : 0 ≤ L) : 2*B ≤ allowance B L := by
  unfold allowance
  nlinarith

theorem zeroth (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c)
    (h₀ : base ∘ Profile.test U s n = mean q (sites K Y w))
    (hp : (T).Positive (mean q V)) (h : (T).Restores (mean q V) z J B L c) :
    |coeff 0 ((T).series G x)| ≤ allowance B L^(w.length+1) ∧
    |z| ≤ allowance B L^(w.length+1) ∧
    |coeff 0 ((T).series G x) - z| ≤ Real.exp (-c*J) * allowance B L^(w.length+1) := by
  have hq : (T).Positive Q := h₀.symm ▸ hp
  have hr : (T).Restores Q z J B L c := h₀.symm ▸ h
  have he := (T).measured G (Profile.test_graded U s n) hq x hr
  have hu := Meet.Graph.prediction_bound
    ((T).actual_restored G Q (Profile.test_graded U s n) hq hq x hr) hB
  rw [WordJet.Table.actual_prediction] at hu
  have hs : |coeff 0 ((T).series G x)| ≤ (2*B)^(T).legs.card := by
    rw [← (T).ordinary_eq G Q (Profile.test_graded U s n) hq hq,Arm.Ordinary.term]
    exact hu
  rw [panel_card] at hs he
  have hA : 2 ≤ allowance B L := by linarith [enough hB hL]
  have hv : 2*B*(1+L) ≤ allowance B L := by unfold allowance; nlinarith
  have h₁ := hs.trans (pow_le_pow_left₀ (by linarith) (enough hB hL) _)
  have h₂ := he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by nlinarith) hv _) (Real.exp_pos _).le)
  have h₃ := h₂.trans (mul_le_of_le_one_right (pow_nonneg (by linarith) _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))))
  have h₄ : 2*allowance B L^w.length ≤ allowance B L^(w.length+1) := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hA (pow_nonneg (by linarith) _)).trans_eq (mul_comm _ _)
  have h₅ : allowance B L^w.length ≤ allowance B L^(w.length+1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  refine ⟨h₁.trans h₅,?_,h₂.trans ?_⟩
  · rw [abs_sub_comm] at h₃
    have ht := abs_sub_le z (coeff 0 ((T).series G x)) 0
    simp only [sub_zero] at ht
    linarith
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
