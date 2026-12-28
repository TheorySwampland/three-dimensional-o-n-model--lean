module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic.Anchor

/-! At the critical temperature, use one periodic side threshold
for both local comparisons, the axial guide and the occupation estimate.
The admissible ratio drop is chosen before the scale gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

open PhaseDiagram.Threshold (Side)

theorem periodic_power_of_clock {ρ F ξ U : ℝ} {m : ℕ} (hρ : 0 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hξ : 0 < ξ) (hU : 0 < U) (hc : Clock ρ F U m) :
    ∃ ε > (0:ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ H > (0:ℝ), ∀ k j r s l B : ℕ,
      4 ≤ l → l < L → L * 2^j ≤ s →
      1 ≤ r → 12*r ≤ 2^j → r ∣ 2^j → 2^j ≤ 2^k * r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      relative betaChi (2^j) ≤ ε * relative betaChi r →
      ∀ᶠ P : Side in atTop, Region.Labels P ξ (H * ((2:ℝ)^k)^3) s (2^j) l L B := by
  obtain ⟨e,he,K,hK,L₁,hL₁,hlocal⟩ := Diagonal.uniform hρ hh hF
  obtain ⟨A,hA,ha⟩ := Periodic.eventual_anchor hρ hh (zero_lt_one.trans_le hF)
  obtain ⟨L₂,hL₂,hi⟩ := inner
  let p : Price := ⟨e,K,max U (U*e),A,he,hK,hU.trans_le (le_max_left ..),hA⟩
  refine ⟨p.threshold ξ,p.threshold_pos hξ,max 128 (max L₁ L₂),le_max_left ..,?_⟩
  intro L hL
  have hl : 12 ≤ L := by omega
  have hw := (hlocal K le_rfl L (by omega)).2
  refine ⟨p.loss 1,p.loss_pos le_rfl,?_⟩
  intro k j r s l B hl₀ hl' hs hr hsep hdiv hsize hsmall hbig hdrop
  have a : Pair p Label.critical ξ (2^k) r (2^j) :=
    ⟨hr,hsep,hdiv,hsize,hdrop⟩
  rw [show p.loss 1 * ((2:ℝ)^k)^3 = p.loss (2^k) by
    simp only [Price.loss,constant,Nat.cast_pow,Nat.cast_two,Nat.cast_one]
    ring]
  refine a.periodic hξ hl₀ hl' hl hs ?_ ?_ ?_
    (hc.periodic he a.outer hbig hl (hi L (by omega) Label.critical _ a.outer))
  · cases j with
    | zero => rw [pow_zero] at hsep; omega
    | succ i => exact ha s i L (by omega) hbig
  · filter_upwards [hw _ a.outer hbig] with P hP o z q hq
    exact hP o z q hq _ (Finset.Subset.refl _) (volume a.outer z)
  · filter_upwards [hw _ hr hsmall] with P hP o z q hq
    exact hP o z q hq _ (Finset.Subset.refl _) (volume hr z)

theorem periodic_of_clock {ρ F ξ U : ℝ} {m : ℕ} (hρ : 0 ≤ ρ) (hh : ρ < 3)
    (hF : 1 ≤ F) (hξ : 0 < ξ) (hU : 0 < U) (hc : Clock ρ F U m) :
    ∃ ε > (0:ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ H : ℕ → ℝ, (∀ k, 0 < H k) ∧ ∀ k j r s l B : ℕ,
      4 ≤ l → l < L → L * 2^j ≤ s →
      1 ≤ r → 12*r ≤ 2^j → r ∣ 2^j → 2^j ≤ 2^k * r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F r →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
      relative betaChi (2^j) ≤ ε * relative betaChi r →
      ∀ᶠ P : Side in atTop, Region.Labels P ξ (H k) s (2^j) l L B := by
  obtain ⟨ε,hε,L₀,hL₀,h⟩ := periodic_power_of_clock hρ hh hF hξ hU hc
  refine ⟨ε,hε,L₀,hL₀,?_⟩
  intro L hL
  obtain ⟨H,hH,hg⟩ := h L hL
  exact ⟨fun k => H * ((2:ℝ)^k)^3,fun _ => by positivity,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
