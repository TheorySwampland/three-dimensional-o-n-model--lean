module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move the matched test to the smaller disk, exchange the two
sides by modular conjugation and restore the target amplitude.
All choices use the same physical space and vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Thermal.Dose.Transport.Physical.Quarter (Reading)

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

def Price {B : VonNeumannAlgebra H} (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (z : H) (d : ℝ) (N : ℕ) (A : ℝ) :=
  ∀ T : ℝ, 2 ≤ T → ∃ Y : Row.self B.commutant, expect Ω Y.val = 0 ∧
    ‖Y‖ ≤ A * T^d ∧ ‖Row.opposite u v Y - z‖ ≤ A * T^(d-(N:ℝ))

include S in
theorem price (he : unitRadial J l p z = exp (-d) • z) {N : ℕ}
    (X : Row.self (M (disc 1))) (hX : ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ = 0)
    (hb : ∀ r ∈ Ioc (0:ℝ) 1, ‖radial J l p r (Row.quarter q.disk.1 q.disk.2 X - z)‖ ≤
        r^(N:ℝ) * ‖Row.quarter q.disk.1 q.disk.2 X - z‖)
    {A : ℝ} (ha : ‖X‖ ≤ A) (ha' : ‖Row.quarter q.disk.1 q.disk.2 X-z‖ ≤ A) :
    Price q.disk.1 q.disk.2 z d N A := by
  let Q := Row.quarter q.disk.1 q.disk.2
  intro T hT
  have ht : 0 < T := by linarith only [hT]
  have hr : T⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr ht,inv_le_one_of_one_le₀
    (by linarith only [hT])⟩
  obtain ⟨Y,hY,hy⟩ := rescale S q hr X
  obtain ⟨W,hW,hw,h₀⟩ := opposite q.disk.1 q.disk.2 Y
  rw [hy,← S.heats.radial_symmetric hr,vacuum S q hr,hX] at h₀
  have hp := Real.rpow_pos_of_pos ht d
  refine ⟨T^d • W,?_,?_,?_⟩
  · change expect Ω ((T^d : ℝ) • W.val) = 0
    rw [← Complex.coe_smul,UniqueCFT.Entropy.PulseWord.Algebra.expect_apply,
      _root_.smul_apply,inner_smul_right]
    rw [UniqueCFT.Entropy.PulseWord.Algebra.expect_apply] at h₀
    rw [h₀,mul_zero]
  · rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hW.trans (hY.trans ha)) hp.le
  have hz' : (T^d : ℝ) • radial J l p T⁻¹ z = z := by
    rw [S.heats.radial_power he hr,Real.inv_rpow ht.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have h₁ : Row.opposite q.disk.1 q.disk.2 (T^d • W) - z =
      (T^d : ℝ) • radial J l p T⁻¹ (Q X - z) := by
    rw [map_smul,hw,hy,map_sub,smul_sub,hz']
  rw [h₁,norm_smul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (hb _ hr) hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha'
      (Real.rpow_nonneg hr.1.le _)) hp.le).trans_eq ?_
  rw [Real.inv_rpow ht.le,Real.rpow_sub ht]
  ring

include h S in
theorem approximation (hd : 0 < d) (hz : J.act z = z)
    (he : unitRadial J l p z = exp (-d) • z) (N : ℕ) :
    Approximation q.disk.1 q.disk.2 z d N := by
  obtain ⟨X,hX,hb⟩ := centered S h q hd hz he N
  exact ⟨max ‖X‖ ‖Row.quarter q.disk.1 q.disk.2 X-z‖,(norm_nonneg _).trans (le_max_left ..),
    price S q he X hX hb (le_max_left ..) (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
