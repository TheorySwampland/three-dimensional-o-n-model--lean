module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rigidity for one window and all its dilates. The disk and strip
comparisons on each scale must concern the same axis reading and
energy. The past-tip threshold and future offset can depend on scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped ContDiff

def profile (σ : Measure ℝ) (w : ℝ → ℝ) (s : ℝ) :=
  3 * s + Real.log (square σ w s)

def axis (ρ σ : Measure ℝ) (w : ℝ → ℝ) (c : ℝ) :=
  reading ρ (potential c (profile σ w))

/-- A common pair of upper and lower experiments at each dilation. -/
def Comparison (ρ σ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ s, ∃ (K : ℝ → ℝ → ℝ) (E Y : ℝ),
    (∀ᶠ a in atTop, Smearing (fun u => K a (u - a)) (a + Y) E) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Trial (deviation K E (square σ w s) Y) (drift ρ (profile σ w) s) (posterior σ w ψ) s

variable {ρ σ : Measure ℝ} {w F : ℝ → ℝ} {c : ℝ}

theorem Comparison.drift_nonneg (h : Comparison ρ σ w) (hs : Spectrum σ w) (s : ℝ) :
    0 ≤ drift ρ (profile σ w) s := by
  obtain ⟨_, _, _, hu, hl⟩ := h s
  exact (hl 0 contDiff_const HasCompactSupport.zero).nonneg (upper_test (hs.square_pos s) hu)

/-- A constant in the logarithmic density has no influence on the
slope observed after integration from the infinite past. -/
theorem Density.potential_affine (h : Density F) {a : ℝ}
    (ha : ∀ x v, F (x + v) = F x + a * v) :
    potential 0 F = fun s => potential 0 F 0 + a * s := by
  funext s
  have he := (shift_past 0 s).integral_comp (measurableEmbedding_addRight s)
    (fun x => Real.exp (F x))
  simp only [ha, Real.exp_add, integral_mul_const, zero_add] at he
  have ht : total 0 F s = total 0 F 0 * Real.exp (a * s) := by
    simpa only [total, zero_add] using he.symm
  rw [potential, ht, Real.log_mul (h.total_pos le_rfl _).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  rfl

variable [SFinite ρ]

theorem Comparison.monotone (h : Comparison ρ σ w) (hm : Moment ρ) (hs : Spectrum σ w)
    (hd : Density (profile σ w)) (hc : 0 ≤ c) : Monotone (axis ρ σ w c) :=
  (hd.regular hc).monotone hm fun s => (hd.drift_transfer hc hm (h.drift_nonneg hs) s).1

/-- Equality on any nondegenerate time interval gives the full power
law, with exponent determined by the same scalar as in monotonicity. -/
theorem Comparison.power (h : Comparison ρ σ w) (hm : Moment ρ) (hs : Spectrum σ w)
    (hd : Density (profile σ w)) (hc : 0 ≤ c) {p r : ℝ} (hpr : p < r)
    (he : axis ρ σ w c r = axis ρ σ w c p) :
    c = 0 ∧ ∃ q ∈ Ico (1 : ℝ) 3, (∀ s, axis ρ σ w c s = 3 - q) ∧
      (∀ t > (0 : ℝ), laplace σ t = laplace σ 1 * t ^ (-q)) ∧
      ∀ s, square σ w s = square σ w 0 * Real.exp (s * -q) := by
  obtain ⟨s, _, hz⟩ := (hd.regular hc).zero hm hpr he
  obtain ⟨hzero, t, _, ht⟩ := (hd.drift_transfer hc hm (h.drift_nonneg hs) s).2 hz
  obtain ⟨K, E, Y, hu, hl⟩ := h t
  obtain ⟨q, hq, hn⟩ := hs.power_of_trials (upper_test (hs.square_pos t) hu) hl ht
  have ha : potential 0 (profile σ w) = fun u => potential 0 (profile σ w) 0 + (3 - q) * u := by
    apply hd.potential_affine
    intro x v
    unfold profile
    rw [hn (x + v), hn x, Real.log_mul (hs.square_pos _).ne' (Real.exp_pos _).ne',
      Real.log_mul (hs.square_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have hd' := hd.potential_range (le_refl (0 : ℝ)) 0
  have hf : HasDerivAt (potential 0 (profile σ w)) (3 - q) 0 := by
    rw [ha]
    simpa only [mul_one] using!
      (((hasDerivAt_id' (0 : ℝ)).const_mul (3 - q)).const_add (potential 0 (profile σ w) 0))
  rw [hf.deriv] at hd'
  refine ⟨hzero, q, ⟨by linarith [hd'.2], by linarith [hd'.1]⟩, ?_, hq, hn⟩
  intro u
  rw [hzero, axis, ha, reading_affine hm]

theorem Comparison.two_point (h : Comparison ρ σ w) (hm : Moment ρ) (hs : Spectrum σ w)
    (hd : Density (profile σ w)) (hc : 0 ≤ c) {r : ℝ} (hr : 0 < r)
    (he : axis ρ σ w c r = axis ρ σ w c 0) :
    let Δ := (3 - axis ρ σ w c 0) / 2
    c = 0 ∧ Δ ∈ Ico (1 / 2 : ℝ) (3 / 2) ∧ 0 < laplace σ 1 ∧
      ∀ t > (0 : ℝ), laplace σ t = laplace σ 1 * t ^ (-2 * Δ) := by
  obtain ⟨hz, q, hq, ha, hg, _⟩ := h.power hm hs hd hc hr he
  dsimp only
  rw [ha 0]
  refine ⟨hz, ⟨by linarith [hq.1], by linarith [hq.2]⟩, hs.laplace_pos one_pos, ?_⟩
  intro t ht
  rw [hg t ht, show -2 * ((3 - (3 - q)) / 2) = -q by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
