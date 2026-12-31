module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both directions can be measured with a common local
Hölder exponent on a fixed ball about each moving site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)

variable {α β H J b c : ℝ} {f g : Point 2 → ℝ} {p : Point 2}

theorem weaken (h : Cloud.Regular f p α H b) (ha : β ≤ α) (hH : 0 ≤ H)
    (hj : H ≤ J) (hb : c ≤ b) (hc : 34*c ≤ 1) : Cloud.Regular f p β J c := by
  intro y hy
  rcases dist_nonneg (x := y) (y := p) |>.eq_or_lt with he|he
  · rw [dist_eq_zero.mp he.symm,sub_self,abs_zero]
    exact mul_nonneg (hH.trans hj) (rpow_nonneg dist_nonneg _)
  exact (h y (by linarith only [hy,hb])).trans
    (mul_le_mul hj (rpow_le_rpow_of_exponent_ge he (hy.trans hc) ha)
      (rpow_nonneg he.le _) (hH.trans hj))

theorem joint (hf : Cloud.Regular f p α H b) (hg : Cloud.Regular g p α H b) {t : ℝ} (ht : |t| ≤ 1) :
    Cloud.Regular (affine f g t) p α (H+H) b := by
  intro y hy
  rw [show affine f g t y - affine f g t p = (f y - f p) + t*(g y - g p) by
    simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring,add_mul]
  refine (abs_add_le ..).trans (add_le_add (hf y hy) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hg y hy)

def Nearby (u : Ultrafilter ℕ) (f g : ℕ → Point 2 → ℝ) (p : ℕ → Point 2)
    (α H b : ℝ) : Prop :=
  ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1 → Cloud.Regular (affine (f i) (g i) t) (p i) α H b

variable {u : Ultrafilter ℕ} {f₁ g₁ : ℕ → Point 2 → ℝ} {p₁ : ℕ → Point 2}

theorem nearby (hf : Varies u f₁ p₁) (hg : Varies u g₁ p₁) :
    ∃ α > (0:ℝ), ∃ H ≥ (0:ℝ), ∃ b > (0:ℝ), Nearby u f₁ g₁ p₁ α H b := by
  obtain ⟨β,hβ,H,hH,b,hb,h₁⟩ := hf
  obtain ⟨γ,hγ,J,hJ,c,hc,h₂⟩ := hg
  have ha := lt_min hβ hγ
  have hd : 34 * min (min b c) (1/34) ≤ 1 := by
    linarith only [min_le_right (min b c) (1/34)]
  refine ⟨_,ha,_,add_nonneg (hH.trans (le_max_left H J)) (hH.trans (le_max_left H J)),_,
    lt_min (lt_min hb hc) (by norm_num : (0:ℝ) < 1/34),?_⟩
  filter_upwards [h₁,h₂] with i hi hj t ht
  exact joint (weaken hi (min_le_left ..) hH (le_max_left ..)
    ((min_le_left _ _).trans (min_le_left b c)) hd)
    (weaken hj (min_le_right ..) hJ (le_max_right ..)
      ((min_le_left _ _).trans (min_le_right b c)) hd) ht

theorem Nearby.varies (h : Nearby u f₁ g₁ p₁ α H b)
    (hα : 0 < α) (hH : 0 ≤ H) (hb : 0 < b) {t : ℝ} (ht : |t| ≤ 1) :
    Varies u (fun i => affine (f₁ i) (g₁ i) t) p₁ :=
  ⟨_,hα,_,hH,_,hb,h.mono fun _ hi => hi t ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
