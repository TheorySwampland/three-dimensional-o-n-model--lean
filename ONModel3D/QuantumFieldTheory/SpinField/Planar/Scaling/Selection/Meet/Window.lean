module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two local comparisons with a real stationary law propagate
through the whole actual window at any prescribed exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {r a w : ι → ℝ} {u d : ι → ℤ → ℝ} {y : ι → ℤ → E} {M : ℕ}

/-- Arbitrarily slow exponential growth away from the given actual time,
over the entire prescribed window. -/
def Envelope (l : Filter ι) (r a : ι → ℝ) (u : ι → ℤ → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs : ℝ) ≤ r s →
    u s j ≤ C * a s * exp (δ * j.natAbs)

/-- The two local comparisons with a stationary letter law. The actual
speed u is the only speed in the two inequalities. -/
structure Local (l : Filter ι) (r : ι → ℝ) (y : ι → ℤ → E)
    (u d : ι → ℤ → ℝ) (M : ℕ) : Prop where
  displacement : ∀ ε > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs : ℝ) ≤ r s →
    ‖y s (j+1) - y s j‖ ≤ ε * ‖y s j‖ + K * u s j ^ (2*M)
  distance : ∃ K > (0:ℝ), ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs : ℝ) ≤ r s →
    d s j ≤ K * (‖y s j‖ + u s j ^ (2*M))

theorem Envelope.power (h : Envelope l r w (fun s j => |u s j|))
    (hw : ∀ᶠ s in l, w s ∈ Set.Icc (0:ℝ) 1) (hM : 0 < M) (x : ι → E) :
    Envelope l r (scale x w M) (fun s j => u s j ^ (2*M)) := by
  intro δ hδ
  have h₀ : 0 < ((2*M:ℕ):ℝ) := by positivity
  obtain ⟨K, hk, hu⟩ := h _ (div_pos hδ h₀)
  refine ⟨K ^ (2*M), by positivity, ?_⟩
  filter_upwards [hw, hu] with s hs he
  intro j hj
  have hh := pow_le_pow_left₀ (abs_nonneg _) (he j hj) (2*M)
  rw [← abs_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← mul_assoc ((2*M:ℕ):ℝ),
    mul_div_cancel₀ _ h₀.ne'] at hh
  refine (le_abs_self _).trans (hh.trans ?_)
  have hp := pow_le_pow_of_le_one hs.1 hs.2 (show M ≤ 2*M by omega)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp.trans (le_add_of_nonneg_left (norm_nonneg _)))
      (pow_nonneg hk.le _)) (exp_pos _).le

private theorem small_relative {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ε < 1 ∧ 2 * ε * exp δ ≤ exp δ - 1 := by
  have ht : 1 < exp δ := Real.one_lt_exp_iff.mpr hδ
  let ε := (exp δ - 1) / (2 * exp δ)
  have he : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
  refine ⟨ε, he, (div_lt_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith only [ht]
  rw [mul_right_comm 2, mul_comm]
  exact le_of_eq (div_mul_cancel₀ _ (by positivity))

theorem Local.propagate (h : Local l r y u d M)
    (hy : ∀ᶠ s in l, ‖y s 0‖ ≤ a s) (hu : Envelope l r a (fun s j => u s j ^ (2*M))) :
    Envelope l r a (fun s j => ‖y s j‖) := by
  intro δ hδ
  obtain ⟨ε, he, he', ht⟩ := small_relative hδ
  obtain ⟨K, hk, hstep⟩ := h.displacement ε he
  obtain ⟨B, hb, hcost⟩ := hu δ hδ
  let C := max 1 (K * B / ε)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hpay : K * B ≤ ε * C :=
    (div_le_iff₀' he).mp (le_max_right _ _)
  refine ⟨C, hc', ?_⟩
  filter_upwards [hy, hstep, hcost] with s hs he₁ he₂
  have ha := (norm_nonneg _).trans hs
  apply Meet.propagate hδ he he' ht ha hc'.le (hs.trans (le_mul_of_one_le_left ha hc))
  intro j hj
  refine (he₁ j hj).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (he₂ j hj) hk.le).trans ?_
  rw [← mul_assoc K, ← mul_assoc K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay ha) (exp_pos _).le

/-- Strong comparison with a stationary law at every layer in the
window. The growth rate is still arbitrary in both directions. -/
theorem Local.compare (h : Local l r y u d M) (hM : 0 < M)
    (hw : ∀ᶠ s in l, w s ∈ Set.Icc (0:ℝ) 1)
    (hu : Envelope l r w (fun s j => |u s j|)) :
    Envelope l r (scale (fun s => y s 0) w M) d := by
  have hpower := hu.power hw hM (fun s => y s 0)
  have hy := h.propagate (hw.mono fun _ hs => le_add_of_nonneg_right
    (pow_nonneg hs.1 _)) hpower
  intro δ hδ
  obtain ⟨K, hk, hdist⟩ := h.distance
  obtain ⟨C, hc, hC⟩ := hy δ hδ
  obtain ⟨B, hb, hB⟩ := hpower δ hδ
  refine ⟨K * (C+B), by positivity, ?_⟩
  filter_upwards [hdist, hC, hB] with s hs h₁ h₂
  intro j hj
  exact (hs j hj).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (h₁ j hj) (h₂ j hj)) hk.le).trans_eq (by unfold scale; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
