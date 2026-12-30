module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting heat into equal gaps gives a geometric bound for high
spatial differences and allows a reading to be recovered from an interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

local notation "L" => shift b hW ht

theorem power_shift (y : ℂ) (m : ℕ) : L y ^ m = L (m • y) := by
  induction m with
  | zero => rw [pow_zero,zero_nsmul,shift_zero]
  | succ m ih => rw [pow_succ,ih,succ_nsmul,shift_add]

private theorem heat_pow {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    (τ ((u:ℂ)*Complex.I))^m = τ ((((m:ℝ)*u:ℝ):ℂ)*Complex.I) := by
  induction m with
  | zero => simp [time_zero]
  | succ m ih =>
    have h₁ : 0 ≤ (((((m:ℝ)*u:ℝ):ℂ)*Complex.I).im) := by
      simpa using mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) hu
    have h₂ : 0 ≤ (((u:ℂ)*Complex.I).im) := by simpa using hu
    have he : (m:ℝ)*u+u = ((m+1:ℕ):ℝ)*u := by
      push_cast
      ring
    rw [pow_succ,ih,← time_add b hV ht h₁ h₂,
      ← add_mul,← Complex.ofReal_add,he]

/-- Splitting the heat interval into (m) gaps gives geometric decay
of the (m)-th spatial difference. -/
theorem heat_difference (y : ℂ) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    (hy : 8388608*(m:ℝ)*‖y‖ ≤ s) :
    ‖(1-L y)^m * τ ((s:ℂ)*Complex.I)‖ ≤ (1/8:ℝ)^m := by
  let u := s/(m:ℝ)
  let S := τ ((u:ℂ)*Complex.I)
  let R := 1-L y
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hu : 0 < u := div_pos hs hm'
  have hpow : S^m = τ ((s:ℂ)*Complex.I) := by
    change (τ ((u:ℂ)*Complex.I))^m = _
    have he : (m:ℝ)*u = s := by
      dsimp only [u]
      field_simp [hm'.ne']
    rw [heat_pow b hW ht hu.le,he]
  have hcomm : Commute R S := (Commute.one_left _).sub_left
    (shift_time b hW ht y (z := (u:ℂ)*Complex.I) (by simpa using hu.le))
  have hcoef : 1048576*‖y‖/u ≤ 1/8 := by
    apply (div_le_iff₀ hu).mpr
    dsimp only [u]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hm').mpr
    nlinarith only [hy]
  have hnorm : ‖R*S‖ ≤ 1/8 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa only [R,S,mul_apply_eq_comp,sub_apply,one_apply_eq_self] using
      (shift_estimate b hW ht y hu x).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg x))
  change ‖R^m * τ ((s:ℂ)*Complex.I)‖ ≤ _
  rw [← hpow,← hcomm.mul_pow]
  exact (norm_pow_le' (R*S) hm).trans (pow_le_pow_left₀ (norm_nonneg (R*S)) hnorm m)

set_option maxHeartbeats 900000 in
/-- Vanishing on a sufficiently close translated interval determines
the reading at its base point after positive heat. -/
theorem read_step {s : ℝ} (hs : 0 < s) (x : H) (f : H →L[ℂ] ℂ)
    (y d : ℂ) (hd : 8388608 * ‖d‖ ≤ s)
    (h : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → f (L (y + u • d) (τ ((s : ℂ)*Complex.I) x)) = 0) :
    f (L y (τ ((s : ℂ)*Complex.I) x)) = 0 := by
  let S := τ ((s : ℂ)*Complex.I)
  let F := f.comp (L y)
  change F (S x) = 0
  have hlim : Tendsto (fun m : ℕ => (1/2 : ℝ)^m * (‖F‖ * ‖x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (‖F‖ * ‖x‖)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let e : ℂ := (m : ℝ)⁻¹ • d
  let V := L e
  have hv : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul] using shift_contract b hW ht e v
  have hzero (a : ℕ) (ha : m ≤ a) (hb : a ≤ 2*m) : F ((V^a) (S x)) = 0 := by
    let u : ℝ := (a : ℝ)/(m : ℝ)
    have ha' : (m : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hb
    have hu : 1 ≤ u := (le_div_iff₀ hm').mpr (by simpa only [one_mul] using ha')
    have hu' : u ≤ 2 := (div_le_iff₀ hm').mpr hb'
    have hs' : a • e = u • d := by
      dsimp only [e,u]
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_mul_inv]
    have he : V^a = L (a • e) := power_shift b hW ht e a
    change f (L y ((V^a) (S x))) = 0
    rw [he,hs',← mul_apply_eq_comp,← shift_add]
    exact h u hu hu'
  have hscale : (m : ℝ) * ‖e‖ = ‖d‖ := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm'),← mul_assoc,
      mul_inv_cancel₀ hm'.ne',one_mul]
  have hsize : 8388608 * (m : ℝ) * ‖e‖ ≤ s := by
    rwa [mul_assoc,hscale]
  have hnorm : ‖(1-V)^m * S‖ ≤ (1/8 : ℝ)^m :=
    heat_difference b hW ht e hs hm hsize
  have hvx : ‖((1-V)^m) (S x)‖ ≤ (1/8 : ℝ)^m * ‖x‖ :=
    (((1-V)^m * S).le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  refine (Recovery.Plane.Cone.Ray.interval hv (norm_nonneg F) (map_add F) (F.le_opNorm) hzero).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hvx (norm_nonneg F)) (by positivity : 0 ≤ (4 : ℝ)^m)).trans_eq ?_
  rw [show (1/2 : ℝ) = 4*(1/8) by norm_num,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical
end
