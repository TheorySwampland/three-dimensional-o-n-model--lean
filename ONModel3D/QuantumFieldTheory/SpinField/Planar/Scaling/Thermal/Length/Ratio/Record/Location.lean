module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Record.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit.Selection
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! Choose the common-hit experiment after fixing the single record
constant. Its macroscopic margins and its box factor are the same
ones used in the estimate for the split pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Long.Range NearLeg
open Collision.Fusion (B)
open Critical (pointDecayConstant slidingConstant)
open Newton.Contact (Roots)
open Return (Active)

variable {D c ρ K : ℝ} {L : ℕ}

theorem Split.AtRecord.location (h : Split.AtRecord D ρ) (hρ : 2 < ρ)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    ∃ M : ℕ, ∀ (β : Band) (j : ℕ), (2:ℝ)^j * m β ≤ D →
      ∃ i : ℕ, i ≤ j ∧ j ≤ i + M ∧
        Charge.Regular (B (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) ∧
        width (XY.freeState β) ρ j ≤ B (XY.freeState β) (2^i) := by
  have hp := (two_pos.trans hρ).le
  have hC : 1 ≤ (2:ℝ)^ρ := Real.one_le_rpow one_le_two hp
  obtain ⟨H,J,U,_,hs⟩ := CommonHit.of_density ht hd hc hL hK hr (h _ hC)
  have htend := (tendsto_rpow_atTop (sub_pos.mpr hρ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (htend.eventually_gt_atTop
    (pointDecayConstant * slidingConstant * (H.K^4 * U) / c))
  refine ⟨max N (max J H.L),fun β j hw => ?_⟩
  have hν := Active.band β
  obtain ⟨i,hi,hr',he⟩ := dyadicWeight_witness hν.amplitude_pos ρ j
  have hrec := regular_of_record hν.amplitude_pos hν.amplitude_antitone hp hr'
  refine ⟨i,hi,?_,hrec,?_⟩
  · by_contra! hn
    have hs' := hs β β.property i j (by omega) hw hrec
    exact (hN (j-i) (by omega)).not_ge
      (Ratio.radius_bound hc hd H β.property (by omega) hw he hs')
  · refine he.le.trans (mul_le_of_le_one_left (hν.amplitude_pos _).le ?_)
    exact Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hi)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
