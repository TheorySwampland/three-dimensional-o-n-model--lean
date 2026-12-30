module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Rounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coarse covering history already pays for the full likelihood
test of the reference records. This estimate uses only second moments
and the shielding error, with no count of exceptional steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference Meet
open Meet.Reading (record)
open Meet.Sparse (Observation History)
open scoped Classical

private theorem read_step {P T : Pair} (ho : Observation P T (fun _ => 0) (fun _ => 0))
    {x : ℝ} (hx : 0 < x) (h : P.moment 2 ≤ x^108) : badMass T (x^12) ≤ x^84 := by
  obtain ⟨K, hk, hr, hd⟩ := ho
  have hm : T.moment 2 ≤ P.moment 2 := moment_postprocess K hk hr
    (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2.1) 2
  refine (badMass_moment T (pow_pos hx 12)).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [← pow_mul, ← pow_add]
  exact hm.trans h

private theorem read_final {P T : Pair} (ho : Observation P T (fun _ => 0) (fun _ => 0))
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/40) (h : badMass P (x^4) ≤ x^68) :
    T.mass (4*x^2) ≤ x^60 := by
  have hx₁ : x ≤ 1 := hx'.trans (by norm_num)
  have hx₂ : x^2 ≤ x := by simpa only [pow_two] using mul_le_of_le_one_right hx.le hx₁
  have hg : x^3 ≤ x^2 - x^4 := by
    have ht : x + x^2 ≤ 1 := by linarith only [hx', hx₂]
    have hm := mul_le_of_le_one_right (sq_nonneg x) ht
    linarith only [hm]
  have hu := lt_of_sub_pos ((pow_pos hx 3).trans_le hg)
  have hn : 2*x^68 ≤ x^60 * (x^2 - x^4) := by
    have ht : 2*x^5 ≤ 1 := by
      have := pow_le_pow_of_le_one hx.le hx₁ (by decide : 1 ≤ 5)
      linarith only [this,hx']
    calc
      _ = (2*x^5) * (x^60*x^3) := by ring
      _ ≤ x^60*x^3 := mul_le_of_le_one_left (by positivity) ht
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have he := (mass_le T (show 0 ≤ 4*x^2 by positivity)
    (show 4*x^2 ≤ 1 by linarith only [hx₂,hx']))
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (badMass_observation ho (by positivity) hu)
    zero_le_two).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hu)]
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans hn

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : ℕ → Letters A} {n K k : ℕ} {T : Pair} {N ε u c : ℝ}

theorem cover_tail (h : Cover p q n K T N ε u c k) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/40)
    (hN : N*x^7 ≤ 1) (hε : ε ≤ x^84)
    (hm : ∀ i ≤ K, (record (p i) (q i) (box n)).moment 2 ≤ x^108) :
    T.mass (4*x^2) ≤ x^60 := by
  obtain ⟨F, ho, hl, hs, _, hf⟩ := h
  have h₁ : F.length*x^7 ≤ 1 := (mul_le_mul_of_nonneg_right hl (pow_pos hx _).le).trans hN
  have h₂ : F.Shield (x^(4*17+16)) := fun i hi =>
    ⟨(hs i hi).1.mono hε, (hs i hi).2.mono hε⟩
  refine read_final ho hx hx' (history_bad_of_powers (k := 17) hx hx' h₁ h₂ ?_)
  intro i hi
  obtain ⟨j,hj,hj₁,hj₂⟩ := hf i hi
  exact ⟨read_step hj₁ hx (hm j hj), read_step hj₂ hx (hm j hj)⟩

/-- The reference log threshold is larger than the square root
of the scale and still smaller than the signed core threshold. -/
theorem cover_log {d Q : ℝ} (h : Cover p q n K T N (d^6) u c k) (hd : 0 < d)
    (hx : d^(1/60:ℝ) ≤ 1/40) (hQ : Q * d^(1/60:ℝ) ≤ 1)
    (hN : N ≤ Q * d^(-(1/10:ℝ)))
    (hm : ∀ i ≤ K, (record (p i) (q i) (box n)).moment 2 ≤ Q*d^2) :
    T.mass (4*d^(1/30:ℝ)) ≤ d := by
  let x := d^(1/60:ℝ)
  have hx₀ : 0 < x := Real.rpow_pos_of_pos hd _
  have hx₁ : x ≤ 1 := hx.trans (by norm_num)
  have hx₂ : x^2 = d^(1/30:ℝ) := by
    rw [show x = d^(1/60:ℝ) from rfl, ← Real.rpow_mul_natCast hd.le]
    norm_num
  have hx₆ : x^6 = d^(1/10:ℝ) := by
    rw [show x = d^(1/60:ℝ) from rfl, ← Real.rpow_mul_natCast hd.le]
    norm_num
  have hx₆₀ : x^60 = d := by
    rw [show x = d^(1/60:ℝ) from rfl, ← Real.rpow_mul_natCast hd.le]
    norm_num
  have hn : N*x^7 ≤ 1 := by
    rw [Real.rpow_neg hd.le, ← hx₆] at hN
    refine (mul_le_mul_of_nonneg_right hN (pow_pos hx₀ _).le).trans ?_
    rw [pow_succ x 6, ← mul_assoc, mul_assoc Q, inv_mul_cancel₀ (pow_pos hx₀ _).ne', mul_one]
    exact hQ
  have hε : d^6 ≤ x^84 := by
    rw [← hx₆₀, ← pow_mul]
    exact pow_le_pow_of_le_one hx₀.le hx₁ (by decide)
  have h₁ : Q*d^2 ≤ x^108 := by
    rw [← hx₆₀, ← pow_mul, show 60*2 = 1+119 by decide, pow_add, pow_one, ← mul_assoc]
    exact (mul_le_of_le_one_left (pow_pos hx₀ _).le hQ).trans
      (pow_le_pow_of_le_one hx₀.le hx₁ (by decide))
  rw [← hx₂]
  exact (cover_tail h hx₀ hx hn hε (fun i hi => (hm i hi).trans h₁)).trans_eq hx₆₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
