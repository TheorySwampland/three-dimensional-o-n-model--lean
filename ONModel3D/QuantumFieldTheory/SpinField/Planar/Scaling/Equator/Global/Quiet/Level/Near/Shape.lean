module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Axisymmetric sources in stereographic coordinates. The bridge
agrees with the rescaled cap on the whole positive hemisphere. The
rim agrees with its reflection near the same hemisphere and is
constant off a narrow tube around the separating circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Real Set
open Critical.Interaction (radius)
open Inversion (denominator denominator_pos)
open QFTInfra.Foundation (Point)
open scoped ContDiff

def axis (x : Point 2) := (1 - radius x ^ 2 / 4) / denominator x
def time (x : Point 2) := x 0 / denominator x
def cap (d c z : ℝ) := (1 + c*z)^(-d)
def cut (s z : ℝ) := Real.smoothTransition (2+z/s)
def bridge (d c s z : ℝ) := 1 + cut s z * (cap d c z - 1)
def band (s : ℝ) (x : Point 2) := cut s (axis x) * cut s (-time x)
def rim (d c s : ℝ) (x : Point 2) := 1 + band s x * (bridge d c s (-axis x) - 1)

def source (d U : ℝ) (p : Point 2 → ℝ) (x : Point 2) := U * Sphere.weight d x * p x
def radial (d U : ℝ) (a : ℝ → ℝ) := source d U (a ∘ axis)
def reverse (a : ℝ → ℝ) (z : ℝ) := a (-z)

theorem denominator_one (x : Point 2) : 1 ≤ denominator x :=
  le_add_of_nonneg_right (by positivity)

theorem axis_abs (x : Point 2) : |axis x| ≤ 1 := by
  rw [axis,abs_div,abs_of_pos (denominator_pos x),div_le_one (denominator_pos _),denominator]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_pos one_pos,abs_of_nonneg (by positivity)])

theorem axis_smooth : ContDiff ℝ ∞ axis :=
  (contDiff_const.sub (Sphere.smooth_radius.div_const _)).div
    (contDiff_const.add (Sphere.smooth_radius.div_const _)) fun x => (denominator_pos x).ne'

theorem time_smooth : ContDiff ℝ ∞ time :=
  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).div (contDiff_const.add (Sphere.smooth_radius.div_const _))
    fun x => (denominator_pos x).ne'

theorem cut_range (s z : ℝ) : cut s z ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem band_range (s : ℝ) (x : Point 2) : band s x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (cut_range _ _).1 (cut_range _ _).1,
    (mul_le_of_le_one_right (cut_range _ _).1 (cut_range _ _).2).trans (cut_range _ _).2⟩

theorem cut_smooth (s : ℝ) : ContDiff ℝ ∞ (cut s) :=
  smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _))

theorem band_smooth (s : ℝ) : ContDiff ℝ ∞ (band s) :=
  ((cut_smooth s).comp axis_smooth).mul ((cut_smooth s).comp time_smooth.neg)

variable {s z d c κ : ℝ}

theorem cut_one (hs : 0 < s) (hz : -s ≤ z) : cut s z = 1 := by
  exact smoothTransition.one_of_one_le (by
    have hh := (le_div_iff₀ hs).mpr (show -1*s ≤ z by linarith only [hz])
    linarith only [hh])

theorem cut_zero (hs : 0 < s) (hz : z ≤ -2*s) : cut s z = 0 := by
  exact smoothTransition.zero_of_nonpos (by linarith only [(div_le_iff₀ hs).mpr hz])

theorem bridge_cap (hs : 0 < s) (hz : -s ≤ z) (d c : ℝ) :
    bridge d c s z = cap d c z := by rw [bridge,cut_one hs hz]; ring

theorem bridge_far (hs : 0 < s) (hz : z ≤ -2*s) (d c : ℝ) :
    bridge d c s z = 1 := by rw [bridge,cut_zero hs hz,zero_mul,add_zero]

theorem rim_near (hs : 0 < s) {x : Point 2} (hz : -s ≤ axis x) (ht : time x ≤ s) (d c : ℝ) :
    rim d c s x = reverse (bridge d c s) (axis x) := by
  rw [rim,band,cut_one hs hz,cut_one hs (neg_le_neg ht),one_mul,one_mul,reverse]
  ring

theorem rim_far (hs : 0 < s) {x : Point 2} (h : 2*s ≤ |axis x| ∨ 2*s ≤ time x) (d c : ℝ) :
    rim d c s x = 1 := by
  rcases h with h|h
  · rcases le_abs.mp h with h|h
    · rw [rim,bridge_far hs (by linarith only [h]),sub_self,mul_zero,add_zero]
    rw [rim,band,cut_zero hs (by linarith only [h]),zero_mul,zero_mul,add_zero]
  rw [rim,band,cut_zero (z := -time x) hs (by linarith only [h]),mul_zero,zero_mul,add_zero]

theorem denominator_bounds (hc : |c| ≤ κ) (hz : |z| ≤ 1) :
    1 - κ ≤ 1+c*z ∧ 1+c*z ≤ 1+κ := by
  have h : |c*z| ≤ κ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hc
  have hh := abs_le.mp h
  constructor <;> linarith only [hh.1,hh.2]

theorem cap_bounds (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (hz : |z| ≤ 1) :
    cap d c z ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d)) := by
  obtain ⟨hl,hu⟩ := denominator_bounds hc hz
  have h₀ := sub_pos.mpr hk
  exact ⟨rpow_le_rpow_of_nonpos (h₀.trans_le hl) (by linarith only [hu,hk]) (neg_nonpos.mpr hd),
    rpow_le_rpow_of_nonpos h₀ hl (neg_nonpos.mpr hd)⟩

theorem mix_bounds {x t : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ) (hk : κ < 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d))) :
    1+t*(x-1) ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d)) := by
  have h₁ := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) (neg_nonpos.mpr hd)
  have h₂ := one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hk)
    (sub_le_self _ hκ) (neg_nonpos.mpr hd)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 ht.1,
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_left hx.2 ht.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2)]

theorem bridge_bounds (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) (hz : |z| ≤ 1) :
    bridge d c s z ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d)) :=
  mix_bounds hd ((abs_nonneg _).trans hc) hk (cut_range _ _) (cap_bounds hd hk hc hz)

theorem rim_bounds (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) (x : Point 2) :
    rim d c s x ∈ Icc ((2:ℝ)^(-d)) ((1-κ)^(-d)) :=
  mix_bounds hd ((abs_nonneg _).trans hc) hk (band_range _ _)
    (bridge_bounds hd hk hc _ (by rw [abs_neg]; exact axis_abs _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
