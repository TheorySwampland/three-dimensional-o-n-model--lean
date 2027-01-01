module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For every cutoff, one pair of centered tests in the half disk and outside the double disk approximates a real radial eigenvector to the same order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local notation "A₁" => M (disc 1)

include S h in
theorem collar (hd : 0 < d) (hz : J.act z = z)
    (he : unitRadial J l p z = exp (-d) • z) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ (X : Row.self A₁) (Y : Row.self (A₁).commutant),
        Collar.Pair (M := M) q X Y z (A * T^d) (A * T^(d-(N:ℝ))) := by
  obtain ⟨X,hX,hb⟩ := centered S h q hd hz he N
  let A := max ‖X‖ ‖Row.quarter q.disk.1 q.disk.2 X-z‖
  have ha : ‖X‖ ≤ A := le_max_left ..
  have ha' : ‖Row.quarter q.disk.1 q.disk.2 X-z‖ ≤ A := le_max_right ..
  refine ⟨A,(norm_nonneg _).trans ha,fun T hT => ?_⟩
  have ht : 0 < T := lt_of_lt_of_le two_pos hT
  have hr : T⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr ht,inv_le_one_of_one_le₀
    (by linarith only [hT])⟩
  have hr' : T⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos hT
  obtain ⟨Y,hy,h₀,hY,hw⟩ := Collar.centered_shrink S q hr hr' X hX (T^d)
  have hp := Real.rpow_pos_of_pos ht d
  refine ⟨Y,Collar.assemble S q Y hy h₀ ?_ ?_⟩
  · refine hY.trans ?_
    rw [Real.norm_of_nonneg hp.le,mul_comm]
    exact mul_le_mul_of_nonneg_right ha hp.le
  have hz' : (T^d : ℝ) • radial J l p T⁻¹ z = z := by
    rw [S.heats.radial_power he hr,Real.inv_rpow ht.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have h₁ : Row.quarter q.disk.1 q.disk.2 Y-z = (T^d : ℝ) • radial J l p T⁻¹ (Row.quarter q.disk.1 q.disk.2 X-z) := by
    rw [hw,map_sub,smul_sub,hz']
  rw [h₁,norm_smul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (hb _ hr) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha' (Real.rpow_nonneg hr.1.le _)) hp.le).trans_eq ?_
  rw [Real.inv_rpow ht.le,Real.rpow_sub ht]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
