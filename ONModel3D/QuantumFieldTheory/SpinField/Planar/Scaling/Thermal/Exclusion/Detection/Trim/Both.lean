module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Prediction

/-! Six-arm gain after paying both physical sources. The aspect ratio
and minimum radius can be chosen before the sources and the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

variable {M d ε : ℝ}

theorem both (ht : Current.BoundedTwist) (hd : d ≤ 3) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ R T : ℕ, 64*64 ≤ R ∧ 1 ≤ T ∧ ∀ {t L : ℕ} {p : Wall.Pair}, T ≤ t → R*t ≤ L →
      Support p t L ∧ cost p t L ≤ M * ((L : ℝ)/t)^d →
      (source p).real (three t L 0 ∩ three t L 1) ≤ ε := by
  obtain ⟨C,hC,hbond⟩ := bond ht
  obtain ⟨a,ha,h⟩ := Six.all_of_twist ht
  obtain ⟨r,hr⟩ := (h.joint_small (hd.trans_lt ha)
    (show 0 ≤ C * M by positivity) hε).exists
  obtain ⟨T',hT'⟩ := eventually_atTop.mp hr
  obtain ⟨R,hR⟩ := exists_nat_gt r
  refine ⟨max R (64*64), max 1 T', le_max_right .., le_max_left .., ?_⟩
  intro t L p ht hL hp
  have ht₁ := (le_max_left ..).trans ht
  have hl := (Nat.mul_le_mul_right t (le_max_right ..)).trans hL
  rw [Nat.mul_assoc] at hl
  have ht₂ : (0 : ℝ) < t := Nat.cast_pos.mpr ht₁
  have hratio : r ≤ (L : ℝ) / t := by
    refine hR.le.trans ((le_div_iff₀ ht₂).mpr ?_)
    exact_mod_cast (Nat.mul_le_mul_right t (le_max_left ..)).trans hL
  have hsmall := hT' t ((le_max_right ..).trans ht) (2*t) (by omega) (by omega)
    L hl hratio (4*L) le_rfl
  obtain ⟨hs,hcost⟩ := hp
  have hcmp := hbond hs (F := narrow t L) (narrow_local t L)
  refine (measureReal_mono (to_narrow ht₁ hl)).trans (hcmp.trans ?_)
  have hfactor : C * cost p t L ≤ C * M * ((L : ℝ) / t)^d :=
    (mul_le_mul_of_nonneg_left hcost hC.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hfactor measureReal_nonneg).trans hsmall

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
