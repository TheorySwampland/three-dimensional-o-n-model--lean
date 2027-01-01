module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend small support and screening estimates to all radii by using the base bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

namespace Limit

variable (h : Limit C₀ C E K N T Z ε η b₀ j) (u : Range 1 ρ L c x m)
    (v : Two ε C₀ (a^2*N) ρ L c x V)

include h u v

theorem below (hr : 1 ≤ R) (hs : R ≤ high K C ρ L c x) :
    |V| ≤ T*a^2*radius ρ L c x^E*R^(-ε) := by
  have hh := h.bound
  have hn := h.norm
  have hl := u.size
  have hx := radius_size u
  have hb := hl.trans hx
  have hd : R^ε ≤ K*radius ρ L c x^C :=
    (rpow_le_rpow_of_exponent_le hr h.narrow).trans ((rpow_one R).trans_le hs)
  rw [rpow_neg (zero_le_one.trans hr),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h₀ := (v.short u hn h.small).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans hl) hx (zero_le_one.trans h.unit)) (by positivity))
  refine (mul_le_mul h₀ hd (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right h.root (sq_nonneg a))
    (rpow_le_rpow_of_exponent_le hb h.mix) (by positivity)
    (mul_nonneg (zero_le_one.trans h.pos) (sq_nonneg a)))
  rw [rpow_add (zero_lt_one.trans_le hb)]
  exact le_of_eq (by ring)

theorem support (hr : 1 ≤ R) (hf : high K C ρ L c x ≤ R →
    |V| ≤ Z*a^2*high K C ρ L c x^b₀*R^(-η/2)) :
    |V| ≤ T*a^2*(ρ⁻¹*L*depth c*depth x)^E*R^(-ε) := by
  rw [show ρ⁻¹*L*depth c*depth x = radius ρ L c x by unfold radius; ring]
  rcases le_total R (high K C ρ L c x) with hs | hs
  · exact h.below u v hr hs
  have hl := u.size.trans (radius_size u)
  have ht := h.pos
  exact (hf hs).trans (mul_le_mul (h.enlarged hl a)
    (rpow_le_rpow_of_exponent_le hr (by linarith only [h.decay])) (by positivity) (by positivity))

theorem screen_bound (hx : ρ = 1)
    (hf : 20 ≤ min (depth x) L →
      |V| ≤ Z*a^2*high K C ρ L c x^b₀/min (depth x) L ^ j) :
    |V| ≤ T*a^2*(L*(depth c*depth x))^E/min (depth x) L ^ j := by
  subst ρ
  have hd := depth_one c
  have hr := depth_one x
  have hl := u.size
  have he := one_le_mul_of_one_le_of_one_le hd hr
  have ht := h.pos
  have hm : 0 < min (depth x) L := by positivity
  rcases le_total 20 (min (depth x) L) with hy | hy
  · have hi := hf hy
    rw [high,show radius 1 L c x = L*(depth c*depth x) by unfold radius; rw [inv_one]; ring] at hi
    exact hi.trans (div_le_div_of_nonneg_right
      (h.enlarged (one_le_mul_of_one_le_of_one_le hl he) a) (by positivity))

  rw [le_div_iff₀ (by positivity)]
  have hn := h.norm
  have hi := mul_le_mul (v.short u hn h.small) (pow_le_pow_left₀ hm.le hy j)
    (by positivity) (by positivity)
  have hp := (rpow_le_rpow_of_exponent_le hl h.previous).trans
    (rpow_le_rpow (zero_le_one.trans hl) (le_mul_of_one_le_right (zero_le_one.trans hl) he)
      (zero_le_one.trans h.full))
  exact hi.trans ((le_of_eq (show N*a^2*L^C₀*20^j = N*20^j*a^2*L^C₀ by ring)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h.screen (sq_nonneg a)) hp
      (by positivity) (by positivity)))

end Limit
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
