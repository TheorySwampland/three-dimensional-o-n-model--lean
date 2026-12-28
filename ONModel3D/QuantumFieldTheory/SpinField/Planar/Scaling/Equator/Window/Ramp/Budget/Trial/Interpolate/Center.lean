module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Scale
import Mathlib.Tactic.Ring

/-! At the center, interpolate the dyadic differences up to the
last radius whose entire support fits in the prescribed inner box.
Small boxes only use the bound by two for the original score. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Finset Plan.Scale
open NonGaussian.Qualification (amplitude amplitude_pos)

variable {ν : State} {α C A M : ℝ} {b p : ℕ}

private theorem short (a : Growth ν α C) {k r d : ℕ} (hr : 1 ≤ r) (hd : r ≤ d)
    (hk : d ≤ k) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hy : ∀ x, 0 ≤ Y x) (hu : ∀ x, Y x ≤ 2) :
    (∫ x, Y x^p ∂μ) ≤ (8*C*(k:ℝ)^2 * (amplitude ν d / amplitude ν r))^p := by
  have he := compare a (le_refl 1) hr (by omega) hd
  rw [Nat.cast_one,div_one] at he
  have h₁ := a.constant_pos
  have h₂ := amplitude_pos a.free d
  have h₃ := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) _) (by positivity))
  have hu' : (∫ x, Y x^p ∂μ) ≤ (2:ℝ)^p := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (hy x) p)
      (integrable_const ((2:ℝ)^p)) (ae_of_all _ fun x =>
        pow_le_pow_left₀ (hy x) (hu x) p)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  refine hu'.trans (pow_le_pow_left₀ zero_le_two ?_ _)
  rw [← mul_div_assoc,le_div_iff₀ (amplitude_pos a.free _)]
  exact (mul_le_mul_of_nonneg_left h₃ zero_le_two).trans_eq (by ring)

theorem center (a : Growth ν α C) (hp : 1 ≤ p) (hb : b = 4*p)
    (hM : 0 ≤ M) (hA : 0 < A) (B : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
      [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {r d : ℕ} {Y : Ω → ℝ} {S Z : ℕ → Ω → ℝ}, 1 ≤ r → 128*r ≤ d →
      (∀ x, 0 ≤ Y x) → (∀ x, Y x ≤ 2) →
      (∀ s, 1 ≤ s → 64*b*s ≤ d → Continuous (S s)) →
      (∀ s, 1 ≤ s → 64*b*s ≤ d → ∀ x, 0 ≤ S s x) →
      (∀ s, 1 ≤ s → 64*b*s ≤ d → ∀ x, S s x ≤ M) →
      (∀ s, 1 ≤ s → 64*b*(2*s) ≤ d → Continuous (Z s)) →
      (∀ s, 1 ≤ s → 64*b*(2*s) ≤ d → ∀ x, 0 ≤ Z s x) →
      (∀ m : ℕ, 64*b*2^m ≤ d → ∀ x, Y x ≤ S (2^m) x + ∑ j ∈ range m, Z (2^j) x) →
      (∀ s, 1 ≤ s → 64*b*(2*s) ≤ d → ∀ x, Z s x ≤ S s x + S (2*s) x) →
      (∀ s, 1 ≤ s → 64*b*(2*s) ≤ d →
        (∫ x, Z s x ∂μ) ≤ B*(amplitude ν d / amplitude ν r)*((s:ℝ)/d)^b) →
      (∀ s, 1 ≤ s → 64*b*s ≤ d → 2*r ≤ b*s →
        (∫ x, S s x^(2*p) ∂μ) ≤ (A*amplitude ν (b*s)/amplitude ν r)^(2*p)) →
      (∫ x, Y x^p ∂μ) ≤ (D*(amplitude ν d / amplitude ν r))^p := by
  have hb' : 1 ≤ b := by omega
  obtain ⟨L,hL,hw⟩ := amplitude_bound_of_le a b hb' (p := 2*p) hM hA
  have hk : 1 ≤ 4 * ((32*b:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*(32*b) by omega)
  obtain ⟨D,hD,h⟩ := scale hp hk (hL.trans (le_max_left L B))
  let P := 8*C*((64*b:ℕ):ℝ)^2
  refine ⟨max D P,hD.trans (le_max_left ..),?_⟩
  intro Ω _ _ _ _ μ _ r d Y S Z hr hd hy hu hs hs' hsM hz hz' hsum he hlo hhi
  have hc := a.constant_pos
  have hρ := div_pos (amplitude_pos a.free d) (amplitude_pos a.free r)
  by_cases hk' : 64*b ≤ d
  · obtain ⟨m,hm,hm'⟩ := dyadic_radius (b := 32*b) (d := d) (by omega) (by omega)
    rw [← mul_assoc,← mul_assoc,show 2*32 = (64:ℕ) by norm_num] at hm
    have hm₀ : (2:ℝ)^m ≤ d := by
      exact_mod_cast (Nat.le_mul_of_pos_left (2^m)
        (by omega : 0 < 64*b)).trans hm
    have h₁ (j : ℕ) : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
    have h₂ (j : ℕ) (hj : j ≤ m) : 64*b*2^j ≤ d :=
      (Nat.mul_le_mul_left _ (pow_le_pow_right₀ one_le_two hj)).trans hm
    have h₃ (j : ℕ) (hj : j < m) : 64*b*(2*2^j) ≤ d := by
      rw [← pow_succ']
      exact h₂ _ hj
    have h₄ (j : ℕ) (hj : j ≤ m) : 2*(b*2^j) ≤ d := by
      have hp' := h₂ _ hj
      rw [mul_assoc] at hp'
      omega
    refine (h μ (S := fun j => S (2^j)) (Z := fun j => Z (2^j)) hm₀ hm' hρ.le
      (fun j hj => hs _ (h₁ j) (h₂ j hj)) (fun j hj => hs' _ (h₁ j) (h₂ j hj))
      (fun j hj => hz _ (h₁ j) (h₃ j hj)) (fun j hj => hz' _ (h₁ j) (h₃ j hj))
      hy (hsum m hm) ?_ ?_ ?_).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ..) hρ.le) p)
    · intro j hj x
      rw [pow_succ']
      exact he _ (h₁ j) (h₃ j hj) x
    · intro j hj
      have hlow := hlo _ (h₁ j) (h₃ j hj)
      push_cast at hlow
      rw [hb] at hlow
      exact hlow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right ..) hρ.le) (by positivity))
    intro j hj
    have hhigh := hw μ (h₁ j) hr hd (h₄ j hj) (hs' _ (h₁ j) (h₂ j hj))
      (hsM _ (h₁ j) (h₂ j hj)) (hhi _ (h₁ j) (h₂ j hj))
    push_cast at hhigh
    exact hhigh.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hρ.le) (sq_nonneg _)) _)
  exact (short a hr (by omega) (le_of_not_ge hk') μ hy hu).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right D P) hρ.le) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
