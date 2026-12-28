module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Record.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Joined
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! Closing the split estimate from a single historical charge
record. Log convexity carries the maximum over the bounded number
of intervening scales. A second application of the split estimate,
now with that uniform bound, applies at every inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Long.Range NearLeg
open Collision.Fusion (B)
open Newton.Contact (Roots)
open Return (Active)

variable {D c ρ K : ℝ} {L : ℕ}

/-- A common integer-radius envelope follows from the split estimate
at record inner radii alone. No full meeting estimate is assumed. -/
theorem Split.AtRecord.regular (h : Split.AtRecord D ρ) (hρ : 2 < ρ)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ, (2:ℝ)^j * m β ≤ D →
      Charge.Regular (B (XY.freeState β)) (-ρ) C (2^j) := by
  have hp := (two_pos.trans hρ).le
  have hu : 1 ≤ (2:ℝ)^ρ := Real.one_le_rpow one_le_two hp
  obtain ⟨M,hm⟩ := h.location hρ ht hd hc hL hK hr
  obtain ⟨a,ha,he⟩ := Return.Patch.amplitude_multiple ρ hu (2^M)
  let b := g (betaChi / 2) M ^ 2
  have hb : 0 < b := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let q := max a⁻¹ b⁻¹
  refine ⟨max 1 ((2:ℝ)^ρ * q),le_max_left ..,fun β ht' j hw => ?_⟩
  have hν := Active.of_mem (in_band ht')
  obtain ⟨i,_,hj,hrec,hx⟩ := hm ⟨β,ht'⟩ j hw
  have hq : B (XY.freeState β) (2^i) ≤ q * B (XY.freeState β) (2^j) := by
    rcases eq_zero_or_pos i with rfl | hi
    · have hl : b ≤ B (XY.freeState β) (2^j) :=
        Ratio.floor ht' (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Ratio.amplitude_le_one (in_band ht').1.le _).trans
        ((inv_mul_cancel₀ hb.ne').symm.le.trans
          (mul_le_mul (le_max_right _ _) hl hb.le ((inv_pos.mpr ha).le.trans (le_max_left ..))))
    · have hs : 2^j ≤ 2^M * (2:ℕ)^i := by
        rw [← pow_add,Nat.add_comm M]
        exact Nat.pow_le_pow_right (by decide) hj
      have hl := (he hν i hi hrec).trans (hν.amplitude_antitone hs)
      exact ((le_inv_mul_iff₀ ha).mpr hl).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν.amplitude_pos _).le)
  apply (regular_iff_weight (by positivity)).mpr
  refine (weight_le_dyadicWeight hν.amplitude_pos hν.amplitude_antitone hp j).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hν.amplitude_pos _).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.trans hq) (by positivity)

theorem Split.AtRecord.arm (h : Split.AtRecord D ρ) (hρ : 2 < ρ)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) : ArmSplit D := by
  obtain ⟨C,hC,hreg⟩ := h.regular hρ ht hd hc hL hK hr
  have hp := zero_lt_one.trans_le hC
  intro a A ha
  refine (h C hC a A ha).mono ?_
  rintro B ⟨J,U,hU,hs⟩
  refine ⟨J,U*C,by positivity,fun β hb i j hij hw z e he => ?_⟩
  have hβ := in_band hb
  have hg : 0 < g β j := free_axial_pos hβ.1 _
  have hi := hreg β hb i (dyadic_mono hβ (by omega) hw)
  have hj := Ratio.Mark.width_same (hreg β hb j hw)
  refine (hs β hb i j hij hw hi z e he).trans
    ((mul_le_mul_of_nonneg_left hj (mul_pos hU hg).le).trans_eq ?_)
  have hrel : relative β j = Qualification.amplitude (XY.freeState β) (2^j) / g β j := rfl
  rw [hrel]
  unfold Collision.Fusion.B
  field_simp

/-- The exponent 17/8 supports the eight-mark estimate while still
being strictly larger than the power two in the record argument. -/
theorem Split.AtRecord.full (h : Split.AtRecord D Ratio.Mark.slope)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) : ArmSplit D :=
  h.arm Ratio.Mark.slope_gt ht hd hc hL hK hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
