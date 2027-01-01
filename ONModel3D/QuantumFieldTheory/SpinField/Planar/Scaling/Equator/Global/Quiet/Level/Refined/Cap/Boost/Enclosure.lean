module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The enclosed boost path acts on the real disk algebra for both
signs. The reverse frame rotation preserves every concentric disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open Rigid.Special.Axis.Dilation (core_open core_rotate core_mono)
open Thermal.Dose.Transport.Physical (disk_dilate)

variable (K : Kinematics G) (S : Space G T V) (h : Speed G T) {C R : ℝ}

include S

theorem rotate_disk (a r : ℝ) : conjugate (V a) (disk G r) = disk G r := by
  rw [disk,(S.turn a).image _ (core_open _),core_rotate]

theorem reverse_disk (a r : ℝ) : conjugate (V a)⁻¹ (disk G r) = disk G r :=
  (congrArg (conjugate (V a)⁻¹) (rotate_disk S a r).symm).trans (conjugate_inv _ _)

include K

theorem half (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R)
    (hC : 16*R ≤ w*C) (a : ℝ) (ht : |t| ≤ |σ*log w|+1) :
    conjugate (boostAt G.vacuum (G.net.cut 0) (exp t) * (V a)⁻¹ * scaling h (log (R/C)))
      (disk G 1) ≤ disk G (1/2) := by
  have hc : 0 < C := pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<16) hR).trans_le hC) hw.le
  have hρ := div_pos hR hc
  have hb : R/C ≤ w/16 := (div_le_iff₀ hc).mpr (by linarith only [hC])
  rw [conjugate_mul,disk_dilate h S,Real.exp_log hρ,mul_one,conjugate_mul,
    reverse_disk S,disk,disk,K.boost_image _ (Real.exp_pos _) _ (core_open _)]
  exact G.net.mono (span hs hw h₁ hρ hb ht)

theorem enclosed (hs : |σ| = 1) (hw : 0 < w) (h₁ : w ≤ 1) (hR : 0 < R)
    (hC : 16*R ≤ w*C) (a : ℝ) (ht : |t| ≤ |σ*log w|+1) :
    conjugate (boostAt G.vacuum (G.net.cut 0) (exp t) * (V a)⁻¹ * scaling h (log (R/C)))
      (disk G 1) ≤ disk G 1 :=
  (half K S h hs hw h₁ hR hC a ht).trans (G.net.mono (core_mono (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
