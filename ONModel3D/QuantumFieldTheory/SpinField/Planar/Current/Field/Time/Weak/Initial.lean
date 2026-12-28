module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each fixed graph the full field mass gives a finite initial
constant. Repeated halving removes this graph-dependent quantity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative (block duration duration_pos duration_mono)
open NonGaussian.Threshold (free_at_chi)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {P : Site → V} {A : Finset Site} {N m : ℕ} {ρ f θ U₀ : ℝ}

theorem initial (hρ : ρ < 3) (hf : 0 < f) (hθ : 0 < θ)
    (hcap : ∀ y ∈ A, R.moment (P y) 1 ≤ f) (N m : ℕ) :
    ∃ B : ℝ, ∀ U ≥ B, Control R P A N m ρ f θ U := by
  let M := max 1 (Trail.expectation R 1 / θ)
  have hM : 1 ≤ M := le_max_left ..
  have hmass : Trail.expectation R 1 ≤ θ * M := (div_le_iff₀' hθ).mp (le_max_right ..)
  let d := duration (XY.freeState betaChi) ρ 0
  have hd : 0 < d := duration_pos free_at_chi ρ 0
  have hM₀ := zero_le_one.trans hM
  refine ⟨M*A.card/d,?_⟩
  intro U hU s _ o ho
  have hu : 0 ≤ U := le_trans (by positivity) hU
  have hsize : M*((block o s).card:ℝ) ≤ U * duration (XY.freeState betaChi) ρ s :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ho)) hM₀).trans
      (((div_le_iff₀ hd).mp hU).trans
        (mul_le_mul_of_nonneg_left (duration_mono free_at_chi hρ (Nat.zero_le s)) hu))
  constructor
  · intro y hy k _
    have hd' := (le_mul_of_one_le_left (Nat.cast_nonneg _) hM).trans hsize
    refine (moment_le_mass (Mark.fromSite_mono R (P y)) P _ k).trans ?_
    rw [Mark.fromSite_one]
    exact mul_le_mul (hcap y hy) (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' k) (by positivity) hf.le
  intro k hk _
  refine (moment_le_mass (Trail.expectation_mono R) P _ k).trans ?_
  have hmk := hmass.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hM hk.ne') hθ.le)
  refine (mul_le_mul_of_nonneg_right hmk (by positivity : 0 ≤ ((block o s).card:ℝ)^k)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize k) hθ.le

theorem control_of_halving (hρ : ρ < 3) (hf : 0 < f) (hθ : 0 < θ) (hU : 0 < U₀)
    (hcap : ∀ y ∈ A, R.moment (P y) 1 ≤ f)
    (h : ∀ U ≥ U₀, Control R P A N m ρ f θ U → Control R P A N m ρ f θ (U/2)) :
    Control R P A N m ρ f θ U₀ := by
  have hd (k : ℕ) : Control R P A N m ρ f θ (2^k * U₀) → Control R P A N m ρ f θ U₀ := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hc
      have hh := h _ (le_mul_of_one_le_left hU.le (one_le_pow₀ one_le_two)) hc
      rw [show (2:ℝ)^(k+1)*U₀/2 = 2^k*U₀ by rw [pow_succ]; ring] at hh
      exact ih hh
  obtain ⟨B,hB⟩ := initial hρ hf hθ hcap N m
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/U₀) one_lt_two
  exact hd k (hB _ ((div_lt_iff₀ hU).mp hk).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
