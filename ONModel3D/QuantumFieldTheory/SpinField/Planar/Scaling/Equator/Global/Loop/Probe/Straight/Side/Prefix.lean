module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Shift
import Mathlib.Tactic.NormNum

/-! A finite block of shoulder costs uses just the slope at its last angular cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Window.Pulse Potential

theorem power_total (z : ℝ) (hz : exp z ≤ 1/2000000) (m : ℕ) :
    ∑ j ∈ Finset.range m, (2*opening z j) ^ (1/8:ℝ) ≤ 2 := by
  have step (j : ℕ) :
      (2*opening z j) ^ (1/8:ℝ) ≤ exp (-(j:ℝ)) := by
    have h : 2 * opening z j ≤ exp (-16 * (j:ℝ)) := by
      rw [opening,Window.aperture,sub_eq_add_neg,exp_add,←mul_assoc,neg_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (by linarith only [hz])
    refine (rpow_le_rpow (mul_nonneg zero_le_two (exp_pos _).le) h (by norm_num)).trans ?_
    rw [rpow_def_of_pos (exp_pos _),log_exp,exp_le_exp]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  refine (Finset.sum_le_sum fun j _ => step j).trans ?_
  suffices (∑ j ∈ Finset.range m, exp (-(j:ℝ))) + 2 * exp (-(m:ℝ)) ≤ 2 from
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (exp_pos _).le)).trans this
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : 2*exp (-((m:ℝ)+1)) ≤ exp (-(m:ℝ)) := by
      rw [neg_add, exp_add, exp_neg 1, ← div_eq_mul_inv,← mul_div_assoc,
        div_le_iff₀ (exp_pos _), mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [h,ih]

def Family (S : Finset Sweep.Site → ℝ) (z : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Icc (z-16) z,
    ∀ (t : ℝ) (N : ℕ), 1 ≤ N → ∀ R : ℝ, 0 ≤ R →
    (∀ i : ℕ, (∫ s in Potential.band k, slope S (opening z i/2) (t+s)) ≤
        R * ((N:ℝ)+i)) →
    ∀ m : ℕ, N ≤ m →
      (∑ j ∈ Finset.range m, ∫ s in Potential.band k, debit S (opening w j) (t+s)) ≤
        C * (1 + R * ((m:ℝ)+1))

theorem family (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (h : CompactShell S) (z : ℝ) (hz : exp z ≤ 1/2000000) :
    Family S z := by
  intro k
  by_cases hk : 1 ≤ k
  · obtain ⟨C,hC,hc⟩ := payment hs he h k hk
    obtain ⟨D,hD,hd⟩ := Head.cost_sum hs hf z hz k
    refine ⟨768*C+D,by positivity,fun w hw t N hN R hR hR' m hm => ?_⟩
    have hw' := (exp_le_exp.mpr hw.2).trans hz
    have h₁ := power_total w hw' m
    have h₂ := (far_total hs hf w t k m).trans (mul_le_mul_of_nonneg_left
      ((slope_shift hs hw t k m).trans (hR' (m+1))) (by norm_num))
    rw [Nat.cast_succ] at h₂
    refine (Finset.sum_le_sum (s := Finset.range m)
      (fun j _ => hc _ (opening_small w hw' j) t)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    have h₃ := (charge_shift hs hz hw t k m).trans (hd N hN t R hR hR' m hm)
    have hn : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hp := mul_le_mul_of_nonneg_left hn (mul_nonneg hD hR)
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 16*C by positivity),
      mul_le_mul_of_nonneg_left h₂ hC,h₃,hp,hC,hD,mul_nonneg (mul_nonneg hC hR) (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg hD hR,
      mul_nonneg hC hR,mul_le_mul_of_nonneg_left hn (mul_nonneg hC hR)]
  have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
  subst k
  exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ => by simp [Potential.band]⟩

theorem block (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (h : CompactShell S) (z : ℝ) (hz : exp z ≤ 1/2000000) :
    Leakage.Block S (opening z) (fun j => debit S (opening z j)) := by
  intro k
  obtain ⟨C,hC,hc⟩ := family hs hf he h z hz k
  exact ⟨C,hC,hc z ⟨sub_le_self z (by norm_num),le_rfl⟩⟩

def Reading (S : Finset Sweep.Site → ℝ) (z : ℝ) : Prop :=
  ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ t : ℝ,
    (∫ s in Potential.band k, slope S (opening z j/2) (t+s)) ≤ D * (1+log ((j:ℝ)+1))

def Total (S : Finset Sweep.Site → ℝ) (z : ℝ) : Prop :=
  ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ Icc (z-16) z, ∀ m : ℕ, ∀ t : ℝ,
    (∫ s in Potential.band k, ∑ j ∈ Finset.range m, debit S (opening w j) (t+s)) ≤
      D * (1+log ((m:ℝ)+1))

private theorem extend (i m : ℕ) (hm : 1 ≤ m) :
    1+log ((i:ℝ)+1) ≤ (1 + log ((m:ℝ)+1)) / m * ((m:ℝ)+i) := by
  have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans_le hl
  have h := log_le_sub_one_of_pos (by positivity : 0 < ((i:ℝ)+1)/((m:ℝ)+1))
  rw [log_div (by positivity) (by positivity)] at h
  have he : ((i:ℝ)+1)/((m:ℝ)+1) ≤ (i:ℝ)/m+1 := by
    rw [div_le_iff₀ (by positivity)]
    have hu := div_nonneg (Nat.cast_nonneg (α := ℝ) i) hm'.le
    linarith only [div_mul_cancel₀ (i:ℝ) hm'.ne',hu,hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ hm']
  linarith only [mul_le_mul_of_nonneg_right (h.trans (sub_le_sub_right he _)) hm'.le,
    div_mul_cancel₀ (i:ℝ) hm'.ne',mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      (log_nonneg (by linarith only [hl] : 1 ≤ (m:ℝ)+1))]

theorem Family.total {z : ℝ} (h : Family S z) (hs : StripEntropy S M)
    (hr : Reading S z) : Total S z := by
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  obtain ⟨D,hD,hd⟩ := hr k
  refine ⟨C*(1+2*D),by positivity,fun w hw m t => ?_⟩
  rw [integral_finsetSum _ (fun j _ => debit_integrable hs (opening w j) t k)]
  by_cases hm : 1 ≤ m
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hm'' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hl := log_nonneg (show 1 ≤ (m:ℝ)+1 by linarith only [hm''])
    let R := D * ((1+log ((m:ℝ)+1)) / m)
    have hR : 0 ≤ R := by unfold R; positivity
    have hR' (j : ℕ) := (hd j t).trans ((mul_le_mul_of_nonneg_left
      (extend j m hm) hD).trans_eq (mul_assoc D _ _).symm)
    refine (hc w hw t m hm R hR hR' m le_rfl).trans ?_
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC
    have hw' : R * (m:ℝ) = D * (1+log ((m:ℝ)+1)) := by
      unfold R
      rw [mul_assoc, div_mul_cancel₀ _ hm'.ne']
    linarith only [hl,hw',le_mul_of_one_le_right hR hm'']
  rw [Nat.eq_zero_of_not_pos hm]
  simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_add,log_one,add_zero,mul_one]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
