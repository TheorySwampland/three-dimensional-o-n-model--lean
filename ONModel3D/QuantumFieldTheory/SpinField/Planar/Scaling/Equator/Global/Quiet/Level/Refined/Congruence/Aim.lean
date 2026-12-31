module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Definition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A unit normal written as its vertical and horizontal components.
All intermediate rotations will keep both centres at least a fixed
distance above the south pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Metric Set Real
open Refined.Latitude (belt widths widths_pos widths_sin sin_pos_belt cos_lower)
open scoped ComplexConjugate

structure Aim where
  v : ℝ
  w : ℂ
  unit : v^2 + ‖w‖^2 = 1

namespace Aim

variable {θ r s d φ : ℝ} {p : Aim} {z : ℂ}

def Safe (p : Aim) := -(1/16) ≤ p.v

def mark (d φ : ℝ) : Aim where
  v := cos d
  w := ⟨sin d * cos φ, sin d * sin φ⟩
  unit := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only
    linarith only [sin_sq_add_cos_sq d,congrArg (fun t => sin d^2*t) (sin_sq_add_cos_sq φ)]

def height (p : Aim) (z : ℂ) :=
  ((4-‖z‖^2)*p.v + 4*(conj p.w*z).re)/(4+‖z‖^2)

def cut (p : Aim) (θ r : ℝ) :=
  {z : ℂ | cos r < p.height (Level.orbit (θ,r) • z)}

def pair (p q : Aim) (θ r : ℝ) := p.cut θ r ∪ q.cut θ r

theorem mark_height (d φ : ℝ) (z : ℂ) : (mark d φ).height z = Latitude.height d φ z := by
  simp only [height,mark,Complex.mul_re,Complex.conj_re,Complex.conj_im,Latitude.height]
  ring

theorem mark_cut (θ r d φ : ℝ) : (mark d φ).cut θ r = Bow.cap (θ,r) d φ := by
  ext z
  exact (congrArg (cos r < ·) (mark_height d φ (Level.orbit (θ,r) • z))).to_iff

theorem mark_pair (θ r d φ ψ : ℝ) :
    (mark d φ).pair (mark d ψ) θ r = Bow.join (θ,r) d φ ψ := by
  rw [pair,mark_cut,mark_cut,Bow.join]

theorem v_le (p : Aim) : p.v ≤ 1 := by nlinarith only [p.unit,sq_nonneg ‖p.w‖]
theorem w_le (p : Aim) : ‖p.w‖ ≤ 1 := by nlinarith only [p.unit,sq_nonneg p.v]

theorem cos_bound (ht : θ ∈ belt) : |cos θ| ≤ 1/50 := by
  rw [← sin_pi_div_two_sub]
  exact (abs_sin_le_abs ..).trans (abs_le.mpr
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩)

theorem sin_lower (ht : θ ∈ belt) : 99/100 ≤ sin θ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (cos_bound ht) 2
  rw [sq_abs] at h
  nlinarith only [h,sin_sq_add_cos_sq θ,sin_pos_belt ht]

theorem cos_width (hr : r ∈ widths) : 86/100 ≤ cos r := by
  linarith only [one_sub_sq_div_two_le_cos (x := r),pow_le_pow_left₀ (widths_pos hr).le hr.2.le 2]

theorem sin_width (hr : r ∈ widths) : sin r ≤ 52/100 :=
  (sin_le (widths_pos hr).le).trans hr.2.le

theorem mark_safe (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100))) :
    (mark d φ).Safe := by
  change -(1/16) ≤ cos d
  rcases mem_insert_iff.mp hd with rfl|hd
  · linarith only [cos_lower ht]
  linarith only [one_sub_sq_div_two_le_cos (x := d),pow_le_pow_left₀ hd.1 hd.2 2]

def factor (p : Aim) (θ r : ℝ) := (cos r+cos θ)/(sin θ*(cos r+p.v))

theorem denom (hp : p.Safe) (hr : r ∈ widths) : 0 < cos r + p.v := by
  unfold Safe at hp
  linarith only [hp,cos_width hr]

theorem factor_pos (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) : 0 < p.factor θ r :=
  div_pos (Latitude.sum_pos ht hr) (mul_pos (sin_pos_belt ht) (denom hp hr))

theorem factor_le (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) : p.factor θ r ≤ 6/5 := by
  rw [factor,div_le_iff₀ (mul_pos (sin_pos_belt ht) (denom hp hr))]
  unfold Safe at hp
  linarith only [hp,cos_width hr,(abs_le.mp (cos_bound ht)).2,
    mul_le_mul_of_nonneg_right (sin_lower ht) (denom hp hr).le]

theorem cut_eq (hp : p.Safe) (ht : θ ∈ belt) (hr : r ∈ widths) :
    p.cut θ r = ball (p.factor θ r • p.w) (p.factor θ r * sin r) := by
  have ho := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hd := denom hp hr
  have he : Level.orbit (θ,r)*p.factor θ r = 2/(cos r+p.v) := by
    change 2*sin θ/(cos r+cos θ)*p.factor θ r = _
    have hn := Latitude.sum_pos ht hr
    have hs := sin_pos_belt ht
    rw [factor]
    field_simp
  ext z
  let y := Level.orbit (θ,r) • z
  have he' : dist y ((2/(cos r+p.v)) • p.w) =
      Level.orbit (θ,r)*dist z (p.factor θ r • p.w) := by
    rw [← he,mul_smul,show y = Level.orbit (θ,r) • z from rfl,dist_smul₀,Real.norm_of_nonneg ho.le]
  have hid :
      (cos r+p.v)*(dist y ((2/(cos r+p.v)) • p.w)^2 - (2/(cos r+p.v)*sin r)^2) =
      (4+‖y‖^2)*cos r - ((4-‖y‖^2)*p.v + 4*(conj p.w*y).re) := by
    rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_smul (2/(cos r+p.v)),Real.norm_of_nonneg (div_pos two_pos hd).le]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    field_simp
    linarith only [p.unit,sin_sq_add_cos_sq r]
  change cos r < p.height y ↔ dist z (p.factor θ r • p.w) < p.factor θ r * sin r
  symm
  rw [← mul_lt_mul_iff_right₀ ho,← he',← mul_assoc,he,← sq_lt_sq₀ dist_nonneg
      (mul_pos (div_pos two_pos hd) (widths_sin hr)).le,← sub_neg,← mul_lt_mul_iff_right₀ hd,
      mul_zero,hid,sub_neg,height,lt_div_iff₀' (by positivity)]

end Aim
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
