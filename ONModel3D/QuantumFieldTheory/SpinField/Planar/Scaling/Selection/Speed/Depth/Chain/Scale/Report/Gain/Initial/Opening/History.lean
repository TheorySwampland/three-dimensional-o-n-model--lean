module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from local boxes to an arbitrary finite record.
The transfer uses only the observation inequality, so the full
history needs no separate normalization hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open MeasureTheory Reference
open Meet (Pair)
open Meet.Reading (record)
open Meet.Sparse (Observation)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : ℕ → Letters A} {n K k M z : ℕ} {d x τ N : ℝ} {T : Pair}

private theorem project_bad {P : Pair} (hx : 0 < x) (hx' : x ≤ 1/40) (hk : 2 ≤ k)
    (ho : Observation P T (fun _ => 0) (fun _ => 0))
    (hb : badMass P (x^4) ≤ x^(4*k)) :
    badMass T (x^2) ≤ x^(2*k) := by
  have hu : x ≤ 1 := by linarith only [hx']
  have h₂ : x^2 ≤ 1/2 := by
    have h := pow_le_pow_of_le_one hx.le hu (show 1 ≤ (2:ℕ) by decide)
    rw [pow_one] at h
    linarith only [h,hx']
  have h₄ : x^4 ≤ x^2-x^4 := by
    have h := mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)
    rw [← pow_add] at h
    linarith only [h]
  have ht : x^4 < x^2 := sub_pos.mp ((pow_pos hx _).trans_le h₄)
  refine (badMass_observation ho (pow_nonneg hx.le 4) ht).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr ht)]
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (pow_nonneg hx.le _)))
  rw [← pow_add]
  exact pow_le_pow_of_le_one hx.le hu (by omega)

theorem covered (hd : 0 < d) (hd' : d ≤ 1) (hx : 0 < x) (hx' : x ≤ 1/40)
    (hk : 2 ≤ k) (hM : 1 ≤ M) (hτ : τ ≤ 1/4)
    (hsmall : d^(τ/2) ≤ x^12) (hpay : d^M ≤ x^(4*k+16))
    (hlen : N*x^7 ≤ 1)
    (h : Cover p q n K T N (d^(6*(M:ℝ))) 0 0 z)
    (hb : ∀ i ≤ K, badMass (record (p i) (q i) (box n)) (d^τ) ≤ d^(2*M)) :
    badMass T (x^2) ≤ x^(2*k) := by
  obtain ⟨F,ho,hl,hs,_,hobs⟩ := h
  have hx₁ : d^(τ/2) ≤ 1/2 := by
    have h₁ := pow_le_pow_of_le_one hx.le (show x ≤ 1 by linarith only [hx'])
      (show 1 ≤ (12:ℕ) by decide)
    rw [pow_one] at h₁
    exact hsmall.trans (h₁.trans (by linarith only [hx']))
  have he : d^(6*(M:ℝ)) ≤ x^(4*k+16) := by
    refine le_trans ?_ hpay
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [Nat.cast_nonneg (α := ℝ) M])
  apply project_bad hx hx' hk ho
  refine history_bad_of_powers hx hx' ((mul_le_mul_of_nonneg_right hl (by positivity)).trans hlen)
    (fun i hi => ⟨(hs i hi).1.mono he,(hs i hi).2.mono he⟩) ?_
  intro i hi
  obtain ⟨j,hj,h₁,h₂⟩ := hobs i hi
  have transfer {U : Pair}
      (hu : Observation (record (p j) (q j) (box n)) U (fun _ => 0) (fun _ => 0)) :
      badMass U (x^12) ≤ x^(4*k+16) :=
    (badMass_antitone U hsmall).trans
      ((wash_observation hu hd hd' hτ hx₁ hM (hb j hj)).trans hpay)
  exact ⟨transfer h₁,transfer h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
