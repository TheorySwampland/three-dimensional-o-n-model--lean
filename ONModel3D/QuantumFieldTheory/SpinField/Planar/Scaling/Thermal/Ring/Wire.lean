module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import Mathlib.Topology.Order.LiminfLimsup

/-! The fourth harmonic compares the two *unwired* magnetic windows
to the wired first harmonic in `temperature/window.md` (2) and (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open Filter

/-- The two window eighth moments are measured with their own critical
units. The wired readings are the first and fourth harmonics respectively. -/
structure Wire (M E τ τ₄ : ℝ) : Prop where
  first : τ ∈ Set.Icc 0 1
  fourth : τ₄ ∈ Set.Icc 0 (τ ^ 4)
  comparison : ∃ a b : ℝ, a ≤ M ∧ b ≤ M ∧ |E| ≤ τ₄ * Real.sqrt a * Real.sqrt b

namespace Wire

variable {M E τ τ₄ : ℝ}

/-- No ratio of the two endpoint magnetic units enters the comparison. -/
theorem pairing_le (w : Wire M E τ τ₄) (hM : 0 ≤ M) : E ≤ M * τ₄ := by
  obtain ⟨a, b, ha, hb, h⟩ := w.comparison
  rw [mul_assoc] at h
  have hprod := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg b) (Real.sqrt_nonneg M)
  rw [Real.mul_self_sqrt hM] at hprod
  rw [mul_comm]
  exact (le_abs_self E).trans <| h.trans <| mul_le_mul_of_nonneg_left hprod w.fourth.1

theorem fourth_le_one (w : Wire M E τ τ₄) : τ₄ ≤ 1 :=
  w.fourth.2.trans (pow_le_one₀ w.first.1 w.first.2)

theorem pairing_le_moment (w : Wire M E τ τ₄) (hM : 0 ≤ M) : E ≤ M :=
  (w.pairing_le hM).trans (mul_le_of_le_one_right hM w.fourth_le_one)

/-- Raising the wired estimate to the fourth power also multiplies the
entire mass exponent by four. Here `R` is the rounded lattice radius. -/
theorem pairing_le_exp (w : Wire M E τ τ₄) (hM : 0 ≤ M) {A J R μ : ℝ}
    (hgap : τ ≤ A * Real.exp (-J * R * μ)) :
    E ≤ M * A ^ 4 * Real.exp (-(4 * J) * R * μ) := by
  calc
    E ≤ M * τ₄ := w.pairing_le hM
    _ ≤ M * (A * Real.exp (-J * R * μ)) ^ 4 :=
      mul_le_mul_of_nonneg_left (w.fourth.2.trans (pow_le_pow_left₀ w.first.1 hgap 4)) hM
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc]
      congr 2
      norm_num
      ring

/-- The first two lower bounds of (4). They only use the window comparison
and apply also to nonconstant edge weakenings. -/
theorem harmonic_liminf {P t t₄ : ℕ → ℝ} {L : ℝ}
    (hw : ∀ᶠ i in atTop, Wire M (P i) (t i) (t₄ i)) (hM : 0 < M) (hL : 0 < L)
    (htest : ∀ x < L, ∀ᶠ i in atTop, x < P i) :
    L / M ≤ liminf t₄ atTop ∧ (L / M) ^ (1 / 4 : ℝ) ≤ liminf t atTop := by
  have hfour : ∀ x < L / M, ∀ᶠ i in atTop, x < t₄ i := by
    intro x hx
    filter_upwards [hw, htest _ ((lt_div_iff₀' hM).mp hx)] with i hi hi'
    exact (mul_lt_mul_iff_right₀ hM).mp (hi'.trans_le (hi.pairing_le hM.le))
  have hb₄ := isBoundedUnder_of_eventually_le (hw.mono fun _ hi => hi.fourth_le_one)
  have hb := isBoundedUnder_of_eventually_le (hw.mono fun _ hi => hi.first.2)
  refine ⟨(le_liminf_iff hb₄.isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (hw.mono fun _ hi => hi.fourth.1))).mpr hfour, ?_⟩
  refine (le_liminf_iff hb.isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (hw.mono fun _ hi => hi.first.1))).mpr fun x hx => ?_
  rcases lt_or_ge x 0 with hx' | hx'
  · exact hw.mono fun _ hi => hx'.trans_le hi.first.1
  have hpow : ((L / M) ^ (1 / 4 : ℝ)) ^ 4 = L / M := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (div_pos hL hM).le (by decide : (4 : ℕ) ≠ 0)
  have hsmall : x ^ 4 < L / M := (pow_lt_pow_left₀ hx hx' (by decide : (4 : ℕ) ≠ 0)).trans_eq hpow
  filter_upwards [hw, hfour _ hsmall] with i hi hi'
  exact lt_of_not_ge fun h => (hi'.trans_le hi.fourth.2).not_ge (pow_le_pow_left₀ hi.first.1 h 4)

end Wire

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
