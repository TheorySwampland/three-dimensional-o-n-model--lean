module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Exponent

/-!
# Growth of the magnetic order in the double convexity estimate

This proves copy/degree.md (3). The obstruction to a nearly constant
normalized slope is proved on a finite grid in `Degree.Weak`. Discrete
averages preserve both identities between the mixed difference and
the pure second differences. The quantized slopes force a discrepancy
on the finest grid, while convexity controls the sum of the pure
differences by the oscillation on the full rectangle.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter

namespace Degree

theorem Prepared.initial_bound {g : ℕ → ℝ → ℝ} {N : ℝ} (h : Prepared g N)
    {K j : ℕ} (hk : 2 ≤ (1+rise)^K) (h₁ : 1 ≤ N) (hN : 16 ≤ N^(exponent K))
    (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ N^(exponent K)) :
    g j (N^8) ≤ N^8/2 := by
  have hp : 0 < N := by linarith
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hb : 0 < N^8 := by positivity
  obtain ⟨n,hn,hr⟩ := iteration_count hk hp hN hj hj'
  have hl : (2:ℝ)^n ≤ N :=
    le_trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj : 1 ≤ (j:ℝ))) hn
  have hu : (2:ℝ)^n * N^8 ≤ N^16 := by
    refine (mul_le_mul_of_nonneg_right hl hb.le).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h₁ (by decide)
  have ht := h.iterate n hj hb le_rfl hn hu
  have hq : 8*(j:ℝ) * ratio g j (N^8) ≤ 7/2 := by
    rcases le_total 0 (ratio g j (N^8)) with he | he
    · exact (mul_le_mul_of_nonneg_right hr he).trans ht
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he) (by norm_num)
  rw [ratio, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hq
  apply le_of_mul_le_mul_left _ hjp
  linarith only [hq, mul_pos hjp hb]

end Degree

/-- A common positive power of the order is admissible for every fixed
error constant. Only the lower threshold on the scale depends on it. -/
theorem degree_bound :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ N : ℝ in atTop,
      ∀ G : ℕ → ℝ → ℝ, DiscreteSlope G N → DoubleConvex G N C →
        ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ N^α → G j (N^8) ≤ N^8 := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt 2
    (show 1 < 1+Degree.rise by linarith only [Degree.rise_pos])
  refine ⟨Degree.exponent K, Degree.exponent_pos K, Degree.exponent_lt_one K, ?_⟩
  intro C hc
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*C),
    (tendsto_rpow_atTop (Degree.exponent_pos K)).eventually (eventually_ge_atTop 16)]
      with N h₁ h₂ hN
  intro G hd hg j hj hj'
  have hs := Degree.shift_small hc h₁ h₂
  have he := (Degree.prepared hd hg hc hs).initial_bound hK.le h₁ hN hj hj'
  unfold Degree.center at he
  linarith only [he, hs, mul_nonneg (mul_nonneg hc (sq_nonneg N)) (sq_nonneg (j:ℝ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
