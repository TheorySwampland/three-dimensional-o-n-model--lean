module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! For a prescribed remote axial radius the price of a marked
point is uniform on the closed temperature band. There is no
regularity assumption at the remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)
open Filter
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Charge.Tail (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i R : ℕ} {ρ Z : ℝ}

private theorem short (hν : Active ν) (hi : i ≤ 5)
    (hZ : 2 / amplitude ν (2^5) ≤ Z) (ρ : ℝ) (R : ℕ) : Estimate ν ρ R i Z := by
  intro u v _ hv
  have hu : twoPoint ν u ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  have ht := Return.Label.point_upper hν 0 0 u v
  rw [sub_zero,sub_zero] at ht
  have hh : fourPoint ν 0 0 u v ≤ 2 * twoPoint ν v := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu (hν.twoPoint_nonneg v)]
  have he : amplitude ν (2^5) ≤ width ν ρ i :=
    (hν.amplitude_antitone (Nat.pow_le_pow_right (by decide) hi)).trans
      (Long.Range.self_le_dyadicWeight ..)
  have hp := hν.amplitude_pos (2^5)
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have ha := ((div_le_iff₀ hp).mp hZ).trans (mul_le_mul_of_nonneg_left he hz.le)
  have hb : twoPoint ν v ≤ axial ν R :=
    hν.magnetic_order.le_axis (v := R)
      (by linarith only [hv, Nat.cast_nonneg (α := ℝ) R, show 0 < (2:ℝ)^i by positivity])
  refine hh.trans ((mul_le_mul_of_nonneg_left hb zero_le_two).trans ?_)
  rw [mul_right_comm Z]
  exact mul_le_mul_of_nonneg_right ha (hν.axial_nonneg _)

theorem uniform (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (β : Band) (R i : ℕ), Estimate (XY.freeState β) ρ R i Z := by
  obtain ⟨m,hm,hm',_,hg⟩ := exists_order hρ' 1
  obtain ⟨K,hK,hh⟩ := Ratio.Window.first_bound hρ hm hg
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) (2^5) ^ 2
  obtain ⟨Z,hZ,ha,hf⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (2 / e)).and
      (NearLeg.feedback hm' (32 * 32^ρ) (32^3*K)))).exists
  refine ⟨Z,hZ,fun β R i => ?_⟩
  have hν := Active.band β
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_total i 5 with hi|hi
    · have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos betaChi_pos) _)
      exact short hν hi ((div_le_div_of_nonneg_left zero_le_two he
        (Ratio.floor β.property le_rfl)).trans ha) ρ R
    intro u v hu hv
    obtain ⟨p,q,hp,hq,h⟩ := Ratio.Window.orient hν u v (cast_radius v).symm
    rw [h]
    have hd : 8*(R:ℝ) + 64*(2:ℝ)^i ≤ (radius v:ℝ) := by rwa [cast_radius]
    exact (step hν hi hK (hh β) hZ ih hd (hp.symm ▸ hu : (2:ℝ)^i ≤ ‖p‖) hq).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hf (hν.axial_nonneg R)) (width_pos hν ρ i).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
