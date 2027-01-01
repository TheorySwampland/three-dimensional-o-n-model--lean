module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Line
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial costs on the retained distance band include the growing
multiplier on a distant magnetic endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Tail (Patch)
open Moment.Trial (Run Budget schedule)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {F : Frame} {a B C H K l r d q x b u v p M t R : ℝ} {z : Site}
    {S : Schedule F.ν B} {f g ω : Point 2 → ℝ} {n : ℕ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window}
    {J : Site → ℝ} {i : Fin 3} {e : Mode}


theorem cost_power (hr : Budget Y C H R) (hC : 1 ≤ C) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (M : ℝ) : Power R 16 (cost (schedule Y hB hH (C*R^12) M)) := by
  have hp : Power R 1 (2*B*Source.Expansion.magnetic Y.P) :=
    Power.base hr.base (mul_nonneg (by positivity) (Source.Expansion.magnetic_pos _).le)
      hr.magnetic
  have hh := hr.high hC hB hH (M := M)
  exact ⟨hr.base,hh.nonneg.trans (le_max_left ..),max_le hh.bound
    (hp.weaken (by norm_num : 1 ≤ 16)).bound⟩

theorem factor_power (hj : Bound F e J) (hr : 2000 ≤ R) (hz : ‖F.position z‖ ≤ R) :
    Power R 2 |J z| := by
  refine ⟨hr,abs_nonneg _,(hj z).trans ?_⟩
  have hu : 1 ≤ R := by linarith
  have hm : 1 ≤ depth (F.position z) := by unfold depth; simp
  rw [factor]
  split
  · refine (rpow_le_rpow_of_exponent_le hm (by norm_num : (1/16:ℝ) ≤ 1)).trans ?_
    rw [rpow_one,depth]
    nlinarith
  exact one_le_pow₀ hu

theorem amount_bound (hK : Power R 1 (S.P.C^2)) (hc : Power R 16 (cost S))
    (hj : Power R 2 |d|) :
    |d| * amount S (R^n)⁻¹ ≤ R^((53+14*n:ℕ):ℝ) := by
  have hr := zero_lt_one.trans_le hK.one
  have hu : Power R 1 8 := Power.const hK.large (by norm_num) (by norm_num)
  have hv : Power R n (R^n) := ⟨hK.large,by positivity,le_rfl⟩
  have he := hj.mul (((hu.mul (hc.pow 2)).mul (hv.pow 14)).mul hK)
  rw [amount,rpow_neg (by positivity : 0 ≤ (R^n)⁻¹),show ((R^n)⁻¹)^(14:ℝ) =
    ((R^n)⁻¹)^(14:ℕ) by norm_cast,inv_pow,inv_inv,rpow_natCast]
  exact (he.weaken (show 2+(1+16*2+n*14+1) ≤ 53+14*n by omega)).bound

theorem loss_bound (hK : Power R 1 (S.P.C^2)) (hn : Power R 1 S.N)
    (hs : Power R 18 (cash S)) (hj : Power R 2 |d|)
    (hp : 0 < b) (hb : Power R 2 b⁻¹) (he : 80 ≤ (n:ℝ)*(S.σ/2)) :
    |d| * loss S b (R^n)⁻¹ ≤ R^(-(8:ℝ)) := by
  have hr := zero_lt_one.trans_le hK.one
  have h₃ : Power R 1 3 := Power.const hK.large (by norm_num) (by norm_num)
  have h₈ : Power R 1 8 := Power.const hK.large (by norm_num) (by norm_num)
  have hu := hj.mul (((((h₃.mul hn).mul hs).mul hs).mul (hb.pow 10)).mul (h₈.mul hK))
  have ht : 0 ≤ R := hr.le
  rw [loss,rpow_neg hp.le,show b^(10:ℝ) = b^(10:ℕ) by norm_cast,← inv_pow,
    mul_right_comm _ _ (8*S.P.C^2),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hu.bound (by positivity :
    0 ≤ ((R^n)⁻¹)^(S.σ/2))).trans ?_
  change R^(62:ℕ) * _ ≤ _
  rw [← rpow_natCast,inv_rpow (pow_nonneg ht n),← rpow_neg (pow_nonneg ht n),← rpow_natCast R n,
    ← rpow_mul ht,← rpow_add hr]
  exact rpow_le_rpow_of_exponent_le hK.one (by push_cast; linarith only [he])

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
