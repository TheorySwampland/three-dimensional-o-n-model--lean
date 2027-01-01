module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel
import Mathlib.Tactic.Positivity

/-! The margin between the magnetic factor and the analytic contour makes the normalized Laurent coefficients vanish in the norm of the graph jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset Filter
open Magnetic.Germ (formal specialize)
open Power (shift evaluate_shift)
open scoped Topology Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Network.Flow.Slot (Line extract extract_apply extract_le)

variable {γ t : ℝ} {a : Jet ℂ n}

theorem coefficient_scaled (j : ℕ) (K : Values n (Line X →L[ℝ] Line Y)) :
    shift (a^j) (fun i => extract γ j (K i)) =
      fun i => extract 1 j (((shift (γ⁻¹ • a))^j) K i) := by
  have he : (shift (γ⁻¹ • a)^j) K = (γ⁻¹)^j • shift (a^j) K := by
    refine expand_ext fun f => ?_
    rw [Power.evaluate_pow,smul_pow]
    have hs (r : ℝ) (x : Values n (Line X →L[ℝ] Line Y)) :
        evaluate (r • x) f = r • evaluate x f := by
      simp only [evaluate,Pi.smul_apply,map_smul,Finset.smul_sum,smul_eq_mul,smul_smul]
    rw [hs,evaluate_shift,smul_mul_assoc]
  rw [he]
  funext i
  simp only [Power.shift_at,Pi.smul_apply,map_smul,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_comm]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [extract_apply,_root_.smul_apply,inv_one,one_pow,one_smul]

theorem contour_zero (ha : Jet.constant ℂ n a = (t:ℂ)) (ht : 0 < t) (hg : t < γ)
    (K : Values n (Line X →L[ℝ] Line Y)) :
    Tendsto (fun j : ℕ => shift (a^j) (fun i => extract γ j (K i))) atTop (𝓝 0) := by
  have hp := ht.trans hg
  have he : Jet.constant ℂ n (γ⁻¹ • a) = ((γ⁻¹ * t:ℝ):ℂ) := by
    rw [show Jet.constant ℂ n (γ⁻¹ • a) = γ⁻¹ • Jet.constant ℂ n a from
      LinearMap.map_smul_of_tower (Jet.constant ℂ n).toLinearMap γ⁻¹ a,ha,Complex.real_smul,Complex.ofReal_mul]
  have hh := Local.Radial.bounded_power (X := Line X →L[ℝ] Line Y) he
    (by rw [abs_of_pos (by positivity),inv_mul_lt_iff₀ hp,mul_one]; exact hg)
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [coefficient_scaled,Pi.zero_apply]
  refine squeeze_zero_norm (fun j => ?_) (show Tendsto (fun j : ℕ =>
    ‖(shift (γ⁻¹ • a) : Values n (Line X →L[ℝ] Line Y) →L[ℝ]
      Values n (Line X →L[ℝ] Line Y))^j‖ * ‖K‖) atTop (𝓝 0) from
      by simpa using hh.tendsto_atTop_zero.mul_const ‖K‖)
  have hb := extract_le zero_lt_one j
    (((shift (γ⁻¹ • a))^j) K i)
  rw [inv_one,one_pow,mul_one] at hb
  exact hb.trans ((norm_le_pi_norm _ i).trans (ContinuousLinearMap.le_opNorm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
