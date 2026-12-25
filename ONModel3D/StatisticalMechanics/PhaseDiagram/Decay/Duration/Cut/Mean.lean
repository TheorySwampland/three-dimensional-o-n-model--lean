module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Order
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Power
public import Mathlib.Tactic.Linarith

/-! The mean time of one arm and its powers, summable/duration.md (3). The time law
of the arm is a positive measure, so the power of the mean is at most the mean of the
power, which is counted by the ordered cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

theorem tangent (n : ℕ) (m t : ℝ≥0) :
    ((n + 1 : ℕ) : ℝ≥0) * m ^ n * t ≤ t ^ (n + 1) + n * m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ih) t.coe_nonneg
    rw [← NNReal.coe_le_coe]
    push_cast at h ⊢
    have hm : (0 : ℝ) ≤ (n + 1) * (m : ℝ) ^ n * ((t : ℝ) - m) ^ 2 := by positivity
    have e₁ : (m : ℝ) ^ (n + 1) = m ^ n * m := pow_succ _ _
    have e₂ : (m : ℝ) ^ (n + 1 + 1) = m ^ n * m * m := by rw [pow_succ, pow_succ]
    have e₃ : (t : ℝ) ^ (n + 1 + 1) = t ^ (n + 1) * t := pow_succ _ _
    rw [e₁, e₂, e₃]
    rw [e₁] at h
    nlinarith

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F : Reading I}

/-- Jensen's inequality for the time of one arm, with the ordered cuts. -/
theorem jensen (a : I → ℝ≥0) (f h : I → ℝ) (hF : Measurable F) (hq : 0 ≤ q) (n : ℕ)
    (h₀ : cuts g a h F 0 f q ≠ 0) (h₁ : cuts g a h F 0 f q ≠ ⊤) (h₂ : cuts g a h F 1 f q ≠ ⊤) :
    (cuts g a h F 1 f q / cuts g a h F 0 f q) ^ (n + 1) * cuts g a h F 0 f q ≤
      ((n + 1).factorial : ℝ≥0∞) * cuts g a h F (n + 1) f q := by
  set A := cuts g a h F 0 f q with hA
  set T := cuts g a h F 1 f q with hT
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ≥0∞) = T / A :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.div_ne_top h₂ h₀)⟩
  have he : T = m * A := by rw [hm, ENNReal.div_mul_cancel h₀ h₁]
  have hp := cuts_power g a h hF (n + 1) 0 f hq
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at hp
  rw [← hp, ← hm]
  have ht (s : I → ℝ) : ((n + 1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) ^ n * (elapsed a q s * F s) ≤
      elapsed a q s ^ (n + 1) * F s + (n : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n + 1) * F s := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = elapsed a q s :=
      ⟨_, ENNReal.coe_toNNReal (elapsed_ne_top a q s)⟩
    rw [← ht, ← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    exact_mod_cast tangent n m t
  have hs := Marks.below (mix g f h) hq fun s _ _ => ht s
  have hT' : act (mix g f h) (fun s => elapsed a q s * F s) q = T := mark g a f h hF q
  rw [act_scale (F := fun s => elapsed a q s * F s) _ ((measurable_elapsed a q).mul hF), hT', he,
    act_add (F := fun s => elapsed a q s ^ (n + 1) * F s) _
      (((measurable_elapsed a q).pow_const _).mul hF)
      (fun s => (n : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n + 1) * F s), act_scale _ hF] at hs
  change _ ≤ cuts g a h (fun s => elapsed a q s ^ (n + 1) * F s) 0 f q +
    (n : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n + 1) * A at hs
  have hf : (n : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n + 1) * A ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) h₁
  refine (ENNReal.add_le_add_iff_right hf).mp (le_trans (le_of_eq ?_) hs)
  push_cast
  ring

/-- The part of the squared radius at `x` used by one arm. -/
theorem square_act (f h : I → ℝ) (x : I) (hF : Measurable F) (hq : 0 ≤ q) :
    ENNReal.ofReal (q x) * act (mix g f h) F q =
      act (mix g f h) (fun s => ENNReal.ofReal (s x) * F s) q +
        act (mix g (Pi.single x 1) f) (act (mix g (Pi.single x 1) h) F) q := by
  have hx : Measurable fun s : I → ℝ => ENNReal.ofReal (s x) :=
    (measurable_pi_apply x).ennreal_ofReal
  rw [Signed.two_legs_mix g f h x hF, timed, ← act_scale _ hF,
    ← act_add (F := fun s => ENNReal.ofReal (s x) * F s) _ (hx.mul hF)]
  refine Marks.congr _ hq fun s hs hr => ?_
  rw [spend, ← add_mul, ← ENNReal.ofReal_add (hs x) (sub_nonneg.mpr (hr x)), add_sub_cancel]

/-- The part of the squared radius at `x` used by `k + 1` equal arms. -/
theorem square_iterate (f h : I → ℝ) (x : I) (hF : Measurable F) (hq : 0 ≤ q) (k : ℕ) :
    ENNReal.ofReal (q x) * iterate (mix g f h) (k + 1) F q =
      iterate (mix g f h) (k + 1) (fun s => ENNReal.ofReal (s x) * F s) q +
        ((k + 1 : ℕ) : ℝ≥0∞) * act (mix g (Pi.single x 1) f)
          (act (mix g (Pi.single x 1) h) (iterate (mix g f h) k F)) q := by
  let D (H : Reading I) := act (mix g (Pi.single x 1) f) (act (mix g (Pi.single x 1) h) H)
  induction k generalizing q with
  | zero => simpa [iterate] using square_act g f h x hF hq
  | succ k ih =>
    have hk (n : ℕ) : Measurable (iterate (mix g f h) n F) := measurable_iterate _ hF n
    have hD (n : ℕ) : Measurable (D (iterate (mix g f h) n F)) :=
      measurable_act _ (measurable_act _ (hk n))
    have hx : Measurable fun s : I → ℝ => ENNReal.ofReal (s x) * F s :=
      (measurable_pi_apply x).ennreal_ofReal.mul hF
    have hc : act (mix g f h) (D (iterate (mix g f h) k F)) = D (iterate (mix g f h) (k + 1) F) := by
      change act _ (act _ (act _ _)) = act _ (act _ (act _ _))
      rw [act_comm (mix g f h) _ (measurable_act _ (hk k)), act_comm (mix g f h) _ (hk k)]
    rw [iterate, square_act g f h x (hk (k + 1)) hq, Marks.congr _ hq fun s hs _ => ih hs,
      act_add _ (measurable_iterate _ hx (k + 1)), act_scale _ (hD k)]
    change _ + ((k + 1 : ℕ) : ℝ≥0∞) * act (mix g f h) (D (iterate (mix g f h) k F)) q +
      D (iterate (mix g f h) (k + 1) F) q = _ + _ * D (iterate (mix g f h) (k + 1) F) q
    rw [hc]
    change act (mix g f h) (iterate (mix g f h) (k + 1) _) q + _ + _ =
      act (mix g f h) (iterate (mix g f h) (k + 1) _) q + _
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
