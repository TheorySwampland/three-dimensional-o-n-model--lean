module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside the common reference ball a point of the integration
cell has a wall comparable to its distance from zero. Integer
rounding is allowed at both magnetic points and at the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Equator.Quiet.Profile (width)
open Equator.Quiet.Profile.Insertion (cut_zero cut_one)
open Source.Lattice (siteAt)

def spread (s : ℝ) := exp (s+1) + 1
def minimum (k : ℕ) (s : ℝ) := max 128 (128 * (k:ℝ) * spread s)
def threshold (N : ℕ) (s : ℝ) := max 0 (log N + 1 - s)
def size (x : Point 2) := (1 + ‖x‖) / 64

theorem spread_pos (s : ℝ) : 0 < spread s := by unfold spread; positivity

theorem minimum_pos (k : ℕ) (s : ℝ) : 0 < minimum k s :=
  lt_of_lt_of_le (by norm_num) (le_max_left ..)

variable {s t v R L : ℝ} {k N : ℕ} {F : Frame} {x : Point 2}

theorem width_bound (hN : 64 ≤ N) (ht : threshold N s ≤ t) (hv : |v| ≤ 1) :
    N ≤ width (t+s-v) ∧ (width (t+s-v):ℝ) ≤ spread s * exp t := by
  have ht' : 0 ≤ t := (le_max_left ..).trans ht
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (N:ℝ) ≤ exp (t+s-v) := by
    rw [← Real.log_le_iff_le_exp hn]
    linarith only [(le_max_right ..).trans ht, (abs_le.mp hv).2]
  refine ⟨Nat.cast_le.mp (he.trans (Nat.le_ceil _)), ?_⟩
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  have ha : exp (t+s-v) ≤ exp (s+1)*exp t := by
    rw [← exp_add, exp_le_exp]
    linarith only [(abs_le.mp hv).1]
  unfold spread
  linarith only [ha, one_le_exp ht']

theorem separated (ht : 0 ≤ F.t) (hR : minimum k s ≤ R) (hL : R ≤ L)
    (hx : cut L (F.position (siteAt F x)) ≠ cut R (F.position (siteAt F x))) :
    R ≤ 64 * size x ∧ size x ≤ L ∧
      10 * ((⌊size x * exp F.t⌋₊:ℝ) + ⌊size x * exp F.t⌋₊) < ‖siteAt F x‖ := by
  let z := siteAt F x
  have hp := (minimum_pos k s).trans_le hR
  have h₁ : R < ‖F.position z‖ := lt_of_not_ge fun he =>
    hx ((cut_one (hp.trans_le hL) (he.trans hL)).trans (cut_one hp he).symm)
  have h₂ : ‖F.position z‖ < 4*L := lt_of_not_ge fun he =>
    hx ((cut_zero (hp.trans_le hL) he).trans
      (cut_zero hp (by linarith only [he,hL])).symm)
  have h₃ : |‖F.position z‖ - ‖x‖| ≤ 1 :=
    (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm ..).symm.le.trans
      ((F.position_dist x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  have hl : 128 ≤ R := (le_max_left ..).trans hR
  have hd : 10 * (size x + size x) < ‖F.position z‖ := by
    unfold size
    linarith only [hl, h₁, (abs_le.mp h₃).1]
  refine ⟨by unfold size; linarith only [h₁, (abs_le.mp h₃).2],
    by unfold size; linarith only [hl, hL, h₂, (abs_le.mp h₃).1], ?_⟩
  rw [F.position_norm, lt_div_iff₀ (exp_pos _)] at hd
  have hb := Nat.floor_le (by unfold size; positivity : 0 ≤ size x * exp F.t)
  change _ < ‖z‖
  linarith only [hb,hd]

theorem ratio {w : ℕ} (hk : 0 < k) (ht : 0 ≤ t) (hw : (w:ℝ) ≤ spread s * exp t)
    (hR : minimum k s ≤ R) (hx : R ≤ 64 * size x) :
    1 ≤ size x ∧ k*w ≤ ⌊size x * exp t⌋₊ ∧
      (w:ℝ) / ⌊size x * exp t⌋₊ ≤ 2 * spread s / size x := by
  have hl : 128 ≤ R := (le_max_left ..).trans hR
  have ha : 1 ≤ size x := by linarith only [hl,hx]
  have hp := zero_lt_one.trans_le ha
  have hm := one_le_mul_of_one_le_of_one_le ha (one_le_exp ht)
  have hb := Nat.div_two_lt_floor hm
  have hr : 0 < (⌊size x * exp t⌋₊ : ℝ) := by linarith only [hm,hb]
  refine ⟨ha, (Nat.cast_le (α := ℝ)).mp ?_, ?_⟩
  · rw [Nat.cast_mul]
    have he : 2 * (k:ℝ) * spread s ≤ size x := by
      linarith only [(le_max_right ..).trans hR,hx]
    linarith only [hb, mul_le_mul_of_nonneg_right he (exp_pos t).le,
      mul_le_mul_of_nonneg_left hw (Nat.cast_pos.mpr hk).le]
  rw [div_le_div_iff₀ hr hp]
  linarith only [mul_le_mul_of_nonneg_left hb.le (spread_pos s).le,
    mul_le_mul_of_nonneg_right hw hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
