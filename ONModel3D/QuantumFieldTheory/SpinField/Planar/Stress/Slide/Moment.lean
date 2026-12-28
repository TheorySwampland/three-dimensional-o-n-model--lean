module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Iterate
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Logarithmic convexity of reflected difference moments

For a fixed tangential step and a fixed retreat of the mirror, both
the difference order and the retreat grow linearly with the index.
Reflection at the next mirror gives a midpoint inequality. Thus an
eventual geometric estimate determines the very first ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open Filter
open scoped Topology

theorem initial_ratio {b : ℕ → ℝ} {B q : ℝ} (hq : 0 < q)
    (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, (b (n+1))^2 ≤ b n * b (n+2))
    (hl : ∀ᶠ n in atTop, b n ≤ B * q^n) :
    b 1 ≤ q * b 0 := by
  by_contra! hn
  have h₁ := (mul_nonneg hq.le (hb 0)).trans_lt hn
  have h₀ : 0 < b 0 := pos_of_mul_pos_left
    ((sq_pos_of_pos h₁).trans_le (hc 0)) (hb 2)
  let r := b 1 / b 0
  have hr : q < r := (lt_div_iff₀ h₀).mpr hn
  have hr' := hq.trans hr
  have hg (n : ℕ) : 0 < b n ∧ r * b n ≤ b (n+1) := by
    induction n with
    | zero => exact ⟨h₀,(div_mul_cancel₀ _ h₀.ne').le⟩
    | succ n ih =>
      have hp := (mul_pos hr' ih.1).trans_le ih.2
      refine ⟨hp,le_of_mul_le_mul_left ?_ ih.1⟩
      calc
        b n * (r * b (n+1)) = (r * b n) * b (n+1) := by ring
        _ ≤ (b (n+1))^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih.2 hp.le
        _ ≤ _ := hc n
  have hpow (n : ℕ) : b 0 * r^n ≤ b n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (hg n).2
  have ht : Tendsto (fun n : ℕ => B * (q/r)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hq hr').le
        ((div_lt_one hr').mpr hr)).const_mul B
  obtain ⟨n,hn,hlt⟩ := (hl.and (ht.eventually_lt_const h₀)).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hr' _)] at hlt
  exact hlt.not_ge ((hpow n).trans hn)

variable {X Y : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {i : Fin 3} {h l : ℤ} {a : Site}
variable {p : ℕ}

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (h : ℤ)
    (p : ℕ) (a : Site) (X : Observable) (m : ℕ) : ℝ :=
  pair ν i (h - m * (p : ℤ)) ((incr a)^[m] X) ((incr a)^[m] X)

theorem moment_nonneg (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : Local (upper i h) X) (ha : a i = 0) (m : ℕ) :
    0 ≤ moment ν i h p a X m :=
  (hX.difference ha m).nonneg hr (sub_le_self _ (by positivity))

theorem moment_midpoint (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : Local (upper i h) X) (ha : a i = 0) (m : ℕ) :
    (moment ν i h p a X (m+1))^2 ≤
      moment ν i h p a X m * moment ν i h p a X (m+2) := by
  let b (k : ℕ) := h - (k : ℤ) * p
  let F := (incr a)^[m] X
  have hF : Local (upper i h) F := hX.difference ha m
  have hG := hF.move ha
  have hH : Local (upper i h) (incr a (incr a F)) := hF.difference ha 2
  have he : 2 * b (m+1) - b (m+2) = b m := by
    unfold b
    push_cast
    ring
  have h₁ : 2 * b (m+1) - h ≤ b (m+2) := by
    have hb : b m ≤ h := sub_le_self _ (by positivity)
    omega
  have h₂ : b (m+2) ≤ h := sub_le_self _ (by positivity)
  have hleft : Local (lower i (b (m+2))) (flip i (b (m+1)) (shift a F)) :=
    (hG.flip _).mono (fun _ hy => le_trans hy h₁)
  have hright : Local (upper i (b (m+2))) (incr a (incr a F)) :=
    hH.mono (fun _ hy => h₂.trans hy)
  have hcs := pair_sq_le hr le_rfl hleft hright
  rw [pair_flip hr hG.1,he,pair_shift hr hF.1 hF.1 _ ha,raw_comm] at hcs
  unfold moment
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ (m+1),
    Function.iterate_succ_apply']
  change (pair ν i (b (m+1)) (incr a F) (incr a F))^2 ≤ _
  rw [pair_incr hr (bounded_delta hF.1 a) hF.1 _ ha,neg_sq]
  exact hcs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
