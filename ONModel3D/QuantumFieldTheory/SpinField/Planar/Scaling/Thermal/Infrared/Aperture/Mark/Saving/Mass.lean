module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial cube has a uniform price in units of its own
second harmonic. Summation of the half-shells gives both the
axial comparison and a relative power on the full interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open NonGaussian StatisticalMechanics.PhaseDiagram Thermal.Length

variable {D α L : ℝ}

theorem susceptibility (hα : 0 < α) (hL : 0 < L) (hs : Strict D α L) :
    ∃ C > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, 1 ≤ R → (R:ℝ)*m β ≤ D →
      axialMass β R ≤ 125 * Charge.mass (XY.freeState β) R ∧
      Charge.mass (XY.freeState β) R ≤ C * axialMass β R ∧
      Charge.Regular (Charge.mass (XY.freeState β)) (2*α) (125*C) R := by
  let K := 27 / Power.floor^2
  have hδ := mul_pos two_pos hα
  have hc := sq_pos_of_pos Power.floor_pos
  have hK : 0 < K := by unfold K; positivity
  have hU := sq_pos_of_pos hL
  obtain ⟨C,hC,hk,ha⟩ := scale_constant hδ hK hU
  refine ⟨C,hC,fun β hb R hR hw => ?_⟩
  have hone : Charge.mass (XY.freeState β) 1 ≤ K * axialMass β 1 := by
    refine (initial_mass hb).trans ?_
    rw [show K = 27 / Power.floor^2 from rfl,div_mul_eq_mul_div,le_div_iff₀ hc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [axialMass,Nat.cast_one,one_pow,one_mul]
    exact pow_le_pow_left₀ Power.floor_pos.le (Ratio.floor hb le_rfl) 2
  have hl := lower_mass hb R
  have hu := fun {n : ℕ} (hn : 1 ≤ n) (hnR : n ≤ R) =>
    scale_sum hδ hK hU hC hk ha hone (fun _ h => shell_mass hb h)
      (axialMass_nonneg β R) (axial_regular hs hb hw) hn hnR
  refine ⟨hl,?_,fun n hn hnR => ?_⟩
  · have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
    simpa only [div_self hR'.ne',Real.one_rpow,mul_one] using hu hR le_rfl
  exact (hu hn hnR).trans ((mul_le_mul_of_nonneg_left hl
    (show 0 ≤ C * ((n:ℝ)/R)^(2*α) by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
