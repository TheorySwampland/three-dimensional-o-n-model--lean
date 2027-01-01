module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the shortened window the full length lies in a fixed interval.
This uses both the center condition and the quadratic gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


theorem depth_le (hℓ : 10^4 ≤ ℓ) (hc : ‖c‖ ≤ ℓ/10^4) : depth c ≤ ℓ := by
  unfold depth
  linarith only [hc,hℓ]

theorem shape_short (h : Shape B 1 L c Ω) (hB : B ∈ Icc (1/2:ℝ) 10)
    (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hc : ‖c‖ ≤ ℓ/10^4) : ShortShape B ℓ Ω := by
  have hb : 0 < B := by linarith only [hB.1]
  have hl : 10 ≤ ℓ := by linarith only [hℓ]
  have hs : 0 < ℓ := by linarith
  have hL := (pow_pos hs 2).trans_le ht
  constructor
  · intro y hy
    have hi : B⁻¹ ≤ 2 := (inv_le_comm₀ hb two_pos).mpr (by rw [← one_div]; exact hB.1)
    have hp : ‖B⁻¹ • y-c‖ ≤ L := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
      have hv := mul_le_mul hi hy (norm_nonneg _) zero_le_two
      nlinarith only [hv,hc,ht,hl,mul_le_mul_of_nonneg_right hl hs.le]
    have hr := Source.Motion.quadratic_norm (B⁻¹ • y-c)
    unfold Source.quadratic at hr
    have hh : contour L (B⁻¹ • y-c) ≤ 2 := by
      rw [contour,div_mul_eq_div_div]
      exact (add_le_add le_rfl ((div_le_one (by positivity)).mpr
        (hr.trans (pow_le_pow_left₀ (norm_nonneg _) hp 2)))).trans_eq (by norm_num)
    have hm := log_nonneg (contour_one L (B⁻¹ • y-c))
    have hu := log_le_sub_one_of_pos (zero_lt_one.trans_le (contour_one L (B⁻¹ • y-c)))
    have he := h.height y
    rw [level,log_one,sub_zero] at he
    change |Ω y - (log B + log (contour L (B⁻¹ • y-c)))| ≤ 1 at he
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp he).1,
      (abs_le.mp he).2,hm,hu,hh])
  intro y z _ _ hz
  exact (h.smooth _ _ hz).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (rpow_nonneg (div_nonneg dist_nonneg hb.le) _))

theorem bounds_short (hℓ : 10^4 ≤ ℓ) (ht : ℓ^2 ≤ L) (hc : ‖c‖ ≤ ℓ/10^4)
    (hx : ‖x‖ ≤ ℓ/10^4) : Balance.profile 1 c x ≤ 2*log L := by
  have hl : ℓ ≤ L := (le_self_pow₀ (by linarith only [hℓ] : 1 ≤ ℓ)
    (by norm_num : (2:ℕ) ≠ 0)).trans ht
  rw [Balance.profile,log_one,neg_zero,zero_add,two_mul]
  exact add_le_add (log_le_log (depth_pos _) ((depth_le hℓ hc).trans hl))
    (log_le_log (depth_pos _) ((depth_le hℓ hx).trans hl))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
