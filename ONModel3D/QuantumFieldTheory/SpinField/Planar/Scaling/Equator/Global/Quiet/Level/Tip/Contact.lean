module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Shield
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localization at the two contacts of the new tube. The normal
coordinate in the initial meridian selects the closer contact. Both
contact frames can be moved to the north pole after the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths sin_pos_belt)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace

variable {θ r e h d u w : ℝ} {y : Space}

def meridianNormal (θ : ℝ) (y : Space) := cos θ * y 1 - sin θ * y 0

theorem meridian_unit (hy : ‖y‖ = 1) (θ : ℝ) :
    altitude θ 0 y ^ 2 + meridianNormal θ y ^ 2 + y 2 ^ 2 = 1 := by
  have hh := east_unit 0 y hy
  simp only [east,northward,cos_zero,sin_zero] at hh
  simp only [altitude,east,cos_zero,sin_zero,meridianNormal]
  linear_combination hh + (y 0 ^ 2+y 1 ^ 2) * sin_sq_add_cos_sq θ

namespace Gain

variable (g : Gain θ r d u y)
include g

theorem normal_bound (he : e^2 = 1) (hn : 0 ≤ e*meridianNormal θ y) :
    sin r - 3*u^2 ≤ e*meridianNormal θ y := by
  obtain ⟨hs,-,hc⟩ := radius_bounds g.radius
  have hu := pow_le_pow_left₀ g.pos.le g.short 2
  have hh : 0 ≤ altitude θ 0 y := by
    linarith only [g.deficit,mul_le_mul_of_nonneg_right g.step.2 g.pos.le,hu,hc]
  have ha := pow_le_pow_left₀ hh g.before 2
  have hv := pow_le_pow_left₀ g.across.le g.near 2
  rw [neg_sq] at hv
  by_contra! hi
  have hx := pow_lt_pow_left₀ hi hn (by decide : 2 ≠ 0)
  rw [mul_pow,he,one_mul] at hx
  have ht : 9*u^2 ≤ 6*sin r-1 := by linarith only [hs,hu]
  linarith only [meridian_unit g.unit θ,sin_sq_add_cos_sq r,ha,hv,hx,
    mul_le_mul_of_nonneg_right ht (sq_nonneg u)]

theorem angle_bound (he : e^2 = 1) (hn : 0 ≤ e*meridianNormal θ y) :
    1-4*u^2 ≤ altitude (θ+e*r) 0 y := by
  obtain ⟨hs,-,hc⟩ := radius_bounds g.radius
  have hf : 0 ≤ cos r := by linarith only [hc]
  have hv : 0 ≤ sin r := by linarith only [hs]
  have ha : cos r - u^2 ≤ altitude θ 0 y := by
    linarith only [g.deficit,mul_le_mul_of_nonneg_right g.step.2 g.pos.le]
  have hm : altitude (θ+e*r) 0 y =
      cos r * altitude θ 0 y + sin r * (e*meridianNormal θ y) := by
    rw [altitude,altitude,cos_add,sin_add,signed_sin he,signed_cos he,meridianNormal,
      east,cos_zero,sin_zero]
    ring
  rw [hm]
  linarith only [mul_le_mul_of_nonneg_left ha hf,
    mul_le_mul_of_nonneg_left (g.normal_bound he hn) hv,
    mul_le_of_le_one_left (sq_nonneg u) (cos_le_one r),
    mul_le_of_le_one_left (sq_nonneg u) (sin_le_one r),sin_sq_add_cos_sq r]

theorem near_contact (he : e^2 = 1) (hn : 0 ≤ e*meridianNormal θ y) :
    ‖y - (seamFrame he (θ+e*r) (-d)).base‖ < 4*u := by
  have hy : y 1 ≤ 1 := (le_abs_self _).trans ((component y 1).trans_eq g.unit)
  have hx : 0 ≤ y 1 := by linarith only [g.along]
  have hi : east 0 y - u^2 ≤ east (-d) y := by
    have hc := one_sub_sq_div_two_le_cos (x := -d)
    rw [neg_sq] at hc
    have hh := mul_nonneg (g.trig (s := -d) ⟨le_rfl,neg_nonpos.mpr g.step.1.le⟩).2.1
      g.across.le
    simp only [east,cos_zero,sin_zero]
    linarith only [hh,mul_le_mul_of_nonneg_right hc hx,
      mul_le_of_le_one_right (sq_nonneg d) hy,pow_le_pow_left₀ g.step.1.le g.step.2 2,
      sq_nonneg d]
  have hs : 0 ≤ sin (θ+e*r) := by linarith only [(seam_bounds he g.angle g.radius).2]
  have hh := mul_le_mul_of_nonneg_left hi hs
  have hm := g.angle_bound he hn
  have hc := chord (seamFrame he (θ+e*r) (-d)).norm_base g.unit
  rw [seam_dot] at hc
  unfold altitude at hc hm
  rw [← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) g.pos.le)]
  linarith only [hc,hm,hh,mul_le_of_le_one_left (sq_nonneg u) (sin_le_one (θ+e*r)),
    pow_pos g.pos 2]

end Gain

def contact (e : ℝ) (he : e^2 = 1) (θ r d : ℝ) := seamFrame he (θ+e*r) (-d)

theorem contact_shield (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths)
    (hd : d ∈ Ioc 0 u) (hu : 32*u ≤ w) (hw : 2*w ≤ 1/100)
    (hh : 4*w ≤ h) (hl : h+d ≤ 1) :
    Shield (front (θ,r) h d u) (tube (θ,r) (-d) h) (remote (θ,r) h d)
      (contact e he θ r d) (bends e θ r) w (20*d*u) := by
  have hm : 2*(2*w) ≤ h := by linarith only [hh]
  have hi {z : ℂ} := contact_cut (z := z) he ht hr hd.1.le hw hm hl
  refine ⟨?_,?_,fun z hz => ⟨hz.2,.inl ((hi hz.2).mpr hz.1)⟩,
    remote_disjoint he ht hr hd.1.le hw hm⟩
  · change -(3/4:ℝ) ≤ cos (θ+e*r)
    linarith only [(abs_le.mp (seam_bounds he ht hr).1).1]
  intro z hz
  by_contra hn
  have g := gain_of_front ht hr hd (by linarith only [hu,hw]) (by linarith only [hd.1,hl,hh,hd.2,hu])
    ((hi hz.1.1).mp hz.1.2) hn
  have hc : ‖stereo z - (seamFrame he (θ+e*r) (-d)).base‖ ≤ 2*w := le_of_lt hz.1.1
  have hs := g.depth he hw hc
  rcases hz.2 with hp|hp
  · have hq : w/8 < ‖stereo z - (seamFrame he (θ+e*r) (-d)).base‖ := hp
    have he' : 0 ≤ e*meridianNormal θ (stereo z) := by
      have h₀ := (component (stereo z - (seamFrame he (θ+e*r) (-d)).base) 0).trans hc
      change |stereo z 0 - cos (θ+e*r)| ≤ 2*w at h₀
      have hk := latitude_gap_small he (h₀.trans hw)
      have ha : e * cos (θ+e*r) = e*cos θ*cos r - sin θ*sin r := by
        rw [cos_add,signed_sin he,signed_cos he]
        linear_combination -sin θ*sin r * he
      have hb : |e*cos θ| ≤ 1/50 := by
        rw [abs_mul,show |e| = 1 by
          rcases sq_eq_one_iff.mp he with h|h <;> simp [h],one_mul]
        exact (belt_bounds ht).1
      have hv : |e*cos θ*stereo z 1| ≤ 1/50 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((component _ 1).trans_eq g.unit)).trans hb
      have hq' : |e*cos θ*cos r| ≤ 1/50 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hb
      have hm' : e * stereo z 0 ≤ -(1/4:ℝ) := by
        unfold latitudeGap at hk
        linarith only [(abs_le.mp hk).2,ha,(abs_le.mp hq').2,
          mul_le_mul (belt_bounds ht).2 (radius_bounds hr).1 (by norm_num)
            (sin_pos_belt ht).le]
      unfold meridianNormal
      linarith only [(abs_le.mp hv).1,mul_le_mul_of_nonneg_left hm' (sin_pos_belt ht).le,
        (belt_bounds ht).2]
    linarith only [hq,g.near_contact he he',hu]
  exact (lt_asymm hs ((seamFrame he (θ+e*r) (-d)).panel_depth hp))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H} {T : ℝ}

local notation "𝓜" => planeNet G.net

theorem terminal_fee (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T))
    (hd : d ∈ Ioc 0 u) (hu : 32*u ≤ w) (hw : 2*w ≤ 1/100)
    (hh : 4*w ≤ h) (hl : h+d ≤ 1) {z : ℝ × ℝ} (hz : z ∈ Loop.patch) :
    terminal (ξ T) 𝓜 h d u z ≤
      (Frame.origin 1 (by norm_num)).fee (ξ T) 𝓜 (bends 1 z.1 z.2) w (20*d*u) +
      (Frame.origin (-1) (by norm_num)).fee (ξ T) 𝓜 (bends (-1) z.1 z.2) w (20*d*u) := by
  obtain ⟨θ,r⟩ := z
  have ha := contact_shield (e := 1) (by norm_num) hz.1 hz.2 hd hu hw hh hl
  have hb := contact_shield (e := -1) (by norm_num) hz.1 hz.2 hd hu hw hh hl
  obtain ⟨ma⟩ := Frame.from_north hr ha.visible
  obtain ⟨mb⟩ := Frame.from_north hr hb.visible
  have hp : 0 ≤ h := by linarith only [hd.1,hd.2,hu,hh]
  refine (shield_pair ha hb m c hΩ hr v hw (front_open hz _ _ _) (tube_open hz _ _)
    (front_rim m hr hz _ _ _) (tube_rim m hz _ _) (tube_remote m hz) (front_tube hd.1.le)
    ?_).trans (add_le_add (ma.fee v.unit (ma.source T) hw _ _).symm.le
      (mb.fee v.unit (mb.source T) hw _ _).symm.le)
  intro y hy
  have g := gain_of_front hz.1 hz.2 hd (by linarith only [hu,hw]) hp hy.1
    (fun ht => hy.2 (subset_closure ht))
  have hi : 4*u ≤ 2*w := by linarith only [hd.1,hd.2,hu]
  rcases le_total 0 (meridianNormal θ (stereo y)) with hs|hs
  · exact .inl ((g.near_contact (e := 1) (by norm_num) (by simpa using hs)).trans_le hi)
  exact .inr ((g.near_contact (e := -1) (by norm_num) (by simpa using hs)).trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
