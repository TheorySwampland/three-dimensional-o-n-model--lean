module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even at a weak mass record, slow growth of the saved loss keeps
the maximizing charge radius within a bounded number of dyadic steps.
The charge regularity estimate then follows from log convexity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification Long.Range Filter

theorem weak_regular {ν : State} (hν : IsFreeBoundaryState betaChi ν) {p ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (ht : 0 < τ) (hg : 3 - p + τ < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, IsRecord (mass ν) p j → Slow (saved ν ρ) τ j →
      Charge.Regular (amplitude ν) (-ρ) C (2^j) := by
  obtain ⟨D,_,hs⟩ := saved_le hν hρ hr
  obtain ⟨L,hL⟩ := exists_nat_gt (D / (ρ - (3 - p + τ)))
  have hp : 3 - p ≤ ρ := by linarith only [ht,hg]
  obtain ⟨C,hC,hc⟩ := regular_of_close (amplitude_pos hν) (amplitude_antitone hν)
    (amplitude_logConvex hν) hρ L
  let T (j : ℕ) := IsRecord (mass ν) p j ∧ Slow (saved ν ρ) τ j
  have he : ∀ᶠ j : ℕ in atTop, T j →
      Long.Range.weight (amplitude ν) ρ (2^j) ≤ C * amplitude ν (2^j) := by
    filter_upwards [eventually_gt_atTop L] with j hj h
    obtain ⟨i,hi,hrec,hw⟩ := dyadicWeight_witness (amplitude_pos hν) ρ j
    have hq : smooth (charge ν) ρ j = charge ν i - ρ * ((j : ℝ) - i) := by
      rw [smooth_charge hν, hw, log_dyadic_term (amplitude_pos hν), charge]
      ring
    have hu := (smooth_anti (density ν) hp i).trans (smooth_slide (density ν) (3 - p) hi)
    rw [density_smooth h.1 le_rfl] at hu
    have hlow : loss ν ρ j ≤ saved ν ρ j := le_peak _ le_rfl
    rw [loss, density_smooth h.1 hp, hq] at hlow
    have hhigh := hs i
    rw [loss, smooth_record (show IsRecord (charge ν) (-ρ) i from hrec)] at hhigh
    have hdist : (j : ℝ) - i ≤ L := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
      exact le_trans (by linarith only [hlow,hhigh,hu,h.2 i hi])
        ((div_lt_iff₀' (sub_pos.mpr hg)).mp hL).le
    have hnear : (j : ℝ) ≤ i + (L : ℝ) := by linarith only [hdist]
    exact (regular_iff_weight (by positivity)).mp
      (hc j hj i hi (by exact_mod_cast hnear) hrec hw)
  have hpos (j : ℕ) := amplitude_pos hν (2^j)
  obtain ⟨K,_,hk⟩ := uniform_bound (T := T)
    (b := fun j => Long.Range.weight (amplitude ν) ρ (2^j)) hpos hC he
  refine ⟨max 1 K,le_max_left ..,fun j hj hv => (regular_iff_weight (by positivity)).mpr ?_⟩
  exact (hk j ⟨hj,hv⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hpos j).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
