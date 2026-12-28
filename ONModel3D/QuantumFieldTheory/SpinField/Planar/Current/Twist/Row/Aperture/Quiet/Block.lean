module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import Mathlib.Analysis.SpecificLimits.Basic

/-! When the sparse-deficit estimate fails, take a long block without
any exceptional point. Reserving one block at either end still leaves
a subinterval with growth rate at most fifteen eighths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count sum_count)
open Scaling.Thermal.Length (X)
open NonGaussian.Budget (dyadicLog dyadicLog_mono)

local notation "χ" => dyadicLog (X betaChi)

/-- Each full block of length L either pays the growth bound or
contains an exceptional point. The final incomplete block costs
at most one additional full block. -/
private theorem charge (f : ℕ → ℝ) (hm : Monotone f) (E : Set ℕ)
    {L : ℕ} (hL : 0 < L)
    (h : ∀ t, count E t (t+L) = 0 → 29/16 * (L:ℝ) ≤ f (t+L) - f t)
    (i j : ℕ) (hij : i ≤ j) :
    29/16 * ((j:ℝ) - i) ≤ f j - f i + 29/16 * L * ((count E i j:ℝ) + 1) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : i+L ≤ j
    · let t := j-L
      have hit : i ≤ t := by unfold t; omega
      have htj : t < j := by unfold t; omega
      have he : t+L = j := by unfold t; omega
      have hi := ih t htj hit
      have hp : 29/16 * (L:ℝ) ≤ f j - f t + 29/16 * L * count E t j := by
        by_cases hz : count E t j = 0
        · have hd := h t (by rwa [he])
          rw [he] at hd
          simpa only [hz,Nat.cast_zero,mul_zero,add_zero] using hd
        have hc : (1:ℝ) ≤ count E t j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        exact (le_mul_of_one_le_right (by positivity) hc).trans
          (le_add_of_nonneg_left (sub_nonneg.mpr (hm htj.le)))
      have he' : (t:ℝ) + L = j := by exact_mod_cast he
      rw [← sum_count E hit htj.le,Nat.cast_add]
      linarith only [hi,hp,he']
    have ht : (j:ℝ) ≤ i + (L:ℝ) := by exact_mod_cast (show j ≤ i+L by omega)
    have hn : 0 ≤ 29/16 * (L:ℝ) * count E i j := by positivity
    linarith only [ht,hn,hm hij]

private theorem growth : Monotone χ := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  exact dyadicLog_mono (Scaling.Thermal.Length.positive hb) (Scaling.Thermal.Length.mono hb)

/-- A gap threshold may be prescribed before the length. -/
private theorem flat (h : ¬ Quiet) {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L) :
    ∃ a : ℕ, χ (a+L) - χ a ≤ 29/16 * (L:ℝ) ∧
      ∀ v : ℕ, a ≤ v → v < a+L → Charge.gap (XY.freeState betaChi) (2^v) < ε := by
  classical
  by_contra hn
  let E : Set ℕ := {v | ε ≤ Charge.gap (XY.freeState betaChi) (2^v)}
  have hp (t : ℕ) (ht : count E t (t+L) = 0) : 29/16 * (L:ℝ) ≤ χ (t+L) - χ t := by
    by_contra! ht'
    refine hn ⟨t,ht'.le,fun v hv hv' => ?_⟩
    by_contra! hv''
    have hc : 0 < count E t (t+L) :=
      Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hv,hv'⟩,hv''⟩⟩
    exact hc.ne' ht
  let C := 29/16 * (L:ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine h ⟨ε,(1/16)/C,C,hε,by positivity,?_⟩
  intro i j hij he
  have hb := mul_le_mul_of_nonneg_left he hC.le
  rw [← mul_assoc,mul_div_cancel₀ _ hC.ne'] at hb
  change C * (count E i j : ℝ) ≤ 1/16 * ((j:ℝ)-i) at hb
  unfold C at hb ⊢
  linarith only [charge χ growth E hL hp i j hij,hb]

/-- Summing strict inequalities also gives a strict inequality
when there is at least one summand. -/
private theorem rise {f : ℕ → ℝ} {A : ℝ} {b : ℕ} (i k : ℕ) (hk : 0 < k)
    (h : ∀ m < k, A < f (i+(m+1)*b) - f (i+m*b)) :
    (k:ℝ)*A < f (i+k*b) - f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hl := h k (Nat.lt_succ_self k)
    by_cases hz : k = 0
    · subst k
      simpa using hl
    have hi := ih (by omega) (fun m hm => h m (by omega))
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [hl,hi]

theorem piece (h : ¬ Quiet) {ε : ℝ} (hε : 0 < ε) {b : ℕ} (hb : 0 < b) :
    ∃ i : ℕ, b ≤ i ∧ χ (i+b) - χ i ≤ 15/8 * (b:ℝ) ∧
      ∀ v : ℕ, i-b ≤ v → v < i+b+b → Charge.gap (XY.freeState betaChi) (2^v) < ε := by
  obtain ⟨a,hA,ha⟩ := flat h hε (by positivity : 0 < 64*b)
  obtain ⟨m,hm,hm'⟩ :
      ∃ m < 62, χ (a+b+(m+1)*b) - χ (a+b+m*b) ≤ 15/8 * (b:ℝ) := by
    by_contra! hn
    have ht := rise (f := χ) (A := 15/8*(b:ℝ)) (b := b) (a+b) 62 (by decide) hn
    have h₁ := growth (show a+b+62*b ≤ a+64*b by omega)
    have h₂ := growth (show a ≤ a+b by omega)
    rw [Nat.cast_mul] at hA
    norm_num only [Nat.cast_ofNat] at ht hA
    linarith only [h₁,h₂,hA,ht,Nat.cast_nonneg (α := ℝ) b]
  rw [Nat.add_mul,one_mul,← Nat.add_assoc] at hm'
  have hm'' := Nat.mul_le_mul_right b (show m ≤ 61 by omega)
  exact ⟨a+b+m*b,by omega,hm',fun v hv hv' => ha v (by omega) (by omega)⟩

/-- The chosen interval has length n+1. One interval of the same
length on each side also has uniformly vanishing gap. -/
theorem buffered (h : ¬ Quiet) :
    ∃ i j : ℕ → ℕ, (∀ n, n+1 ≤ i n) ∧ (∀ n, j n = i n + (n+1)) ∧
      (∀ n, χ (j n) - χ (i n) ≤ 15/8 * ((j n:ℝ) - i n)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ v : ℕ,
        i n - (n+1) ≤ v → v < j n + (n+1) → Charge.gap (XY.freeState betaChi) (2^v) < ε := by
  choose i hi hx hg using fun n : ℕ =>
    piece h (by positivity : 0 < 1/((n:ℝ)+1)) (Nat.succ_pos n)
  refine ⟨i,fun n => i n + (n+1),hi,fun _ => rfl,fun n => ?_,fun ε hε => ?_⟩
  · rw [Nat.cast_add,add_sub_cancel_left]
    exact hx n
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with n hn v hv hv'
  exact (hg n v hv hv').trans hn

theorem block (h : ¬ Quiet) :
    ∃ i j : ℕ → ℕ, (∀ n, i n ≤ j n) ∧ Tendsto i atTop atTop ∧
      Tendsto (fun n => j n - i n) atTop atTop ∧
      (∀ n, χ (j n) - χ (i n) ≤ 15/8 * ((j n:ℝ) - i n)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ v : ℕ, i n ≤ v → v < j n → Charge.gap (XY.freeState betaChi) (2^v) < ε := by
  obtain ⟨i,j,hi,hj,hx,hg⟩ := buffered h
  have ht : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  refine ⟨i,j,fun n => by rw [hj]; omega,
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hi n)) ht,
    tendsto_atTop_mono (fun n => ?_) ht,hx,fun ε hε => ?_⟩
  · rw [hj]; omega
  filter_upwards [hg ε hε] with n hn v hv hv'
  exact hn v (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
