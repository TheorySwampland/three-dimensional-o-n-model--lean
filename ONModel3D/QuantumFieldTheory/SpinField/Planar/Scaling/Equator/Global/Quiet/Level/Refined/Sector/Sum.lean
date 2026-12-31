module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Sector.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A geometric series over the two sides of the cut turns the local power into a uniform angular bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector

open Real Set Filter MeasureTheory
open Latitude (widths belt)
open Refined.Stack (Bound)
open scoped ENNReal Topology

variable {u a U s t β K D B σ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ≥0∞}

def Both (f : ℝ → ℝ → ℝ → ℝ≥0∞) (B u : ℝ) :=
  Bound B (f 0 u) ∧ Bound B (f (π-u) π)

def multiplier (σ : ℝ) := 1/(1-(1/2:ℝ)^σ)

theorem multiplier_pos (hσ : 0 < σ) : 1 ≤ multiplier σ := by
  unfold multiplier
  have hp : (1/2:ℝ)^σ < 1 :=
    rpow_lt_one (by norm_num) (by norm_num) hσ
  rw [le_div_iff₀ (sub_pos.mpr hp),one_mul]
  exact sub_le_self _ (by positivity)

theorem recur (hσ : 0 < σ) (hu : 0 < u) (B : ℝ) :
    multiplier σ * B * (u/2)^σ + B*u^σ = multiplier σ * B * u^σ := by
  have hp : (1/2:ℝ)^σ < 1 :=
    rpow_lt_one (by norm_num) (by norm_num) hσ
  rw [show u/2 = (1/2:ℝ)*u by ring,mul_rpow (by norm_num) hu.le,multiplier]
  have hh := (sub_pos.mpr hp).ne'
  field_simp
  ring

theorem assembly (hf : Traversal f) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hU : 0 < U) (h : ∀ u ∈ Icc U (π/2), ∀ s t, Strip U u s t → Bound (B*u^σ) (f s t))
    (n : ℕ) (hu : u ∈ Icc U (π/2)) (hn : u ≤ 2^n*(2*U)) :
    Both f (multiplier σ * B * u^σ) u := by
  have hend (v : ℝ) (hv : v ∈ Icc U (π/2)) (hd : v ≤ 2*U) :
      Both f (multiplier σ * B * v^σ) v := by
    have hv' := hU.trans_le hv.1
    have hh := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB (multiplier_pos hσ)) (rpow_pos_of_pos hv' σ).le
    constructor
    · exact (h _ hv _ _ ⟨le_rfl,hv'.le,by linarith only [hv.2,pi_pos],
        by linarith only,.inl le_rfl,.inl hd⟩).le hh fun _ _ => le_rfl
    exact (h _ hv _ _ ⟨by linarith only [hv.2,pi_pos],sub_le_self _ hv'.le,le_rfl,
      by linarith only,.inr (by linarith only),.inl hd⟩).le hh fun _ _ => le_rfl
  induction n generalizing u with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact hend _ hu hn
  | succ n ih =>
    rcases le_or_gt u (2*U) with hl|hl
    · exact hend _ hu hl
    have hp := hU.trans_le hu.1
    rw [pow_succ] at hn
    obtain ⟨ha,hb⟩ := ih (u := u/2)
      ⟨by linarith only [hl],by linarith only [hp,hu.2]⟩ (by linarith only [hn])
    have h₁ := h _ hu (u/2) u ⟨by positivity,by linarith only [hp],
      by linarith only [hu.2,pi_pos],by linarith only [hp],.inl le_rfl,
      .inr (le_min le_rfl (by linarith only [hu.2,pi_pos]))⟩
    have h₂ := h _ hu (π-u) (π-u/2) ⟨by linarith only [hu.2,pi_pos],
      by linarith only [hp],by linarith only [hp],by linarith only [hp],
      .inr (by linarith only),.inr (le_min (by linarith only [hu.2,pi_pos])
        (by linarith only))⟩
    constructor
    · exact (ha.add h₁).le (recur hσ hp B).le (hf 0 (u/2) u le_rfl (by positivity)
        (by linarith only [hp]) (by linarith only [hu.2,pi_pos]))
    exact (h₂.add hb).le ((add_comm ..).trans (recur hσ hp B)).le
      (hf _ _ _ (by linarith only [hu.2,pi_pos])
        (by linarith only [hp]) (by linarith only [hp]) le_rfl)

theorem full (hf : Traversal f) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hU : U ∈ Ioc 0 (π/2)) (h : ∀ u ∈ Icc U (π/2),
      ∀ s t, Strip U u s t → Bound (B*u^σ) (f s t)) :
    Bound (2*multiplier σ * B * (π/2)^σ) (f 0 π) := by
  have hp : 0 < 2*U := by linarith only [hU.1]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (π/2/(2*U)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨ha,hb⟩ := assembly hf hσ hB hU.1 h n ⟨hU.2,le_rfl⟩ ((div_lt_iff₀ hp).mp hn).le
  rw [show π-π/2 = π/2 by ring] at hb
  exact (ha.add hb).le (le_of_eq (by ring))
    (hf _ _ _ le_rfl (by positivity) (by linarith only [pi_pos]) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Sector
