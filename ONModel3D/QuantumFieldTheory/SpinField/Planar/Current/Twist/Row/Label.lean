module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Pair

/-! At any two qualifying dyadic radii a sufficient drop of
the charge amplitude divided by the magnetic density pays the
two-label loss. The periodic estimate uses only the critical state.
The estimate after identifying a remote set also uses the exterior
comparison supplied by bounded twist. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open PhaseDiagram.Threshold (Side)
open NonGaussian
open Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length

private theorem widen {ρ F : ℝ} (hF : 1 ≤ F) (β : Band) {j : ℕ}
    (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j)) :
    Charge.Regular (amplitude (XY.freeState β)) (-(max 2 ρ)) F (2^j) := by
  intro r h₁ h₂
  have hp : 0 < (↑(2^j:ℕ):ℝ) := by positivity
  have hq : 0 < (r:ℝ) := Nat.cast_pos.mpr h₁
  exact (hr _ h₁ h₂).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (div_pos hq hp) ((div_le_one hp).mpr (Nat.cast_le.mpr h₂))
      (neg_le_neg (le_max_right ..))) (zero_le_one.trans hF))
    ((Return.Active.band β).amplitude_pos _).le)

/-- At the critical temperature the price of the two-label inequality
is at most cubic in the actual ratio of the two charge radii. -/
theorem periodic {ρ F ξ : ℝ} (hh : ρ < 3) (hF : 1 ≤ F) (hξ : 0 < ξ) :
    ∃ ε > (0:ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ H > (0:ℝ), ∀ i j s l B : ℕ, i+4 ≤ j →
      4 ≤ l → l < L → L * 2^j ≤ s →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      Production.relative betaChi (2^j) ≤ ε * Production.relative betaChi (2^i) →
      ∀ᶠ P : Side in atTop,
        Region.Labels P ξ (H * ((2:ℝ)^j / 2^i)^3) s (2^j) l L B := by
  obtain ⟨ε,hε,L₀,hL₀,h⟩ := Production.periodic_power
    (le_max_left 2 ρ) (max_lt (by norm_num) hh) hF hξ
  refine ⟨ε,hε,L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨H,hH,hp⟩ := h L hL
  refine ⟨H,hH,?_⟩
  intro i j s l B hij hl hl' hs hi hj hd
  have he : (2:ℕ)^j = 2^(j-i) * 2^i := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ j)]
  have hsep : 12 * 2^i ≤ (2:ℕ)^j := by
    rw [he]
    exact Nat.mul_le_mul_right _ ((by decide : 12 ≤ (2:ℕ)^4).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show (2:ℝ)^j / 2^i = 2^(j-i) by
    rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega : i ≤ j)]]
  exact hp (j-i) j (2^i) s l B hl hl' hs (one_le_pow₀ one_le_two) hsep
    (by rw [he]; exact dvd_mul_left ..) he.le
    (widen hF critical hi) (widen hF critical hj) hd

/-- Both temperature-band tests use the same separation and the
same price function. Its only scale parameter is the dyadic gap. -/
theorem paired (ht : Current.BoundedTwist) :
    ∃ l₀ : ℕ, 4 ≤ l₀ ∧ ∀ ρ : ℝ, ρ < 3 → ∀ F : ℝ, 1 ≤ F →
      ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ ξ > (0:ℝ),
      ∃ ε > (0:ℝ), ∃ H : ℕ → ℝ, (∀ d, 0 < H d) ∧
      ∀ l ≥ l₀, ∀ L ≥ L₀, l < L → ∀ (β : Band) (n i j N B : ℕ),
      i+10 ≤ j → L*2^j ≤ 2^n → Weak.Peak β n →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j) →
      Production.relative β (2^j) ≤ ε * Production.relative β (2^i) →
      Remote.PairLabel β ξ (H (j-i)) N (2^n) (2^j) l L B := by
  obtain ⟨l₀,hl₀,h⟩ := Production.pair_label ht
  refine ⟨l₀,hl₀,?_⟩
  intro ρ hh F hF
  obtain ⟨L₀,hL₀,hg⟩ := h (max 2 ρ) (le_max_left ..) (max_lt (by norm_num) hh) F hF
  refine ⟨L₀,hL₀,?_⟩
  intro ξ hξ
  obtain ⟨ε,hε,H,hH,hp⟩ := hg ξ hξ
  refine ⟨ε,hε,H,hH,?_⟩
  intro l hl L hL hl' β n i j N B hij hs hpeak hi hj hd
  exact hp l hl L hL hl' β n i j (j-i) N B (by omega) (by omega)
    hs hpeak (widen hF β hi) (widen hF β hj) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
