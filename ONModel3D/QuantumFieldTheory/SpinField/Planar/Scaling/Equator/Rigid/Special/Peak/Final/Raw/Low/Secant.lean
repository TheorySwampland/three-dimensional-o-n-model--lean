module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Threshold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform difference bound for the secant at adjacent positive
curvatures, including the compact upper part of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}
variable {M B T : ℝ} {d' : Data}

theorem threshold_one (D : ℝ) (hk : 16 ≤ k) : 1 ≤ threshold D k := by
  refine one_le_mul_of_one_le_of_one_le one_le_two ?_
  exact one_le_rpow ((by norm_num : (1:ℝ) ≤ 10^9).trans (le_max_left ..))
    (by linarith only [hk])

def Secant (Y Z C D J B K V : ℝ) (m : ℕ) :=
  ∀ {d : Data} {τ ε a M : ℝ}, d.s ≤ 1 → d.s/2 ≤ τ → τ ≤ d.s →
    Access d C K ε a M m → Access (vary d τ) C K ε a M m →
    Account d.F d.w D J B a M Y Z m → 0 < ε →
    |d.value/d.s - (vary d τ).value/τ| ≤ V*a^2*d.s^(3/4:ℝ)

theorem secant (p : Plan Y Z C k m) (hj : 1 ≤ J) (hb : 1 ≤ B) (hk : 1 ≤ K) (D : ℝ) :
    ∃ V > (0:ℝ), Secant Y Z C D J B K V m := by
  obtain ⟨U,hU,hu⟩ := compare p hj hb hk
  let H := threshold D k
  have hh := threshold_one D p.order
  obtain ⟨T,hT,ht⟩ := compact_estimate hh p.power hk
  have hg := sub_pos.mpr ratio_lt
  let V := max (2*U*(1-ratio)⁻¹) (2*T*H)
  refine ⟨V,lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro d τ ε a M hs hl hv e f g he
  have hc := e.valid.curve
  rcases alternative p.order hc hs hl hv D with ⟨ℓ,h,hd⟩|⟨h₁,h₂⟩
  · have hw := sum e.valid f.valid hs (hv.trans hs)
      (by positivity : 0 ≤ U*a^2*d.s^(3/4:ℝ)) (hu h hd e f g he hl hv)
    refine hw.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg a)) (by positivity))
    ring
  have h₃ := (abs_sub _ _).trans (add_le_add (ht e he h₁) (ht f he h₂))
  have hi : 1 ≤ d.s^(3/4:ℝ)*H :=
    (inv_le_iff_one_le_mul₀ (one_pos.trans_le hh)).mp
      (h₁.1.trans (self_le_rpow_of_le_one hc.le hs (by norm_num : (3/4:ℝ) ≤ 1)))
  refine h₃.trans ?_
  refine (show T*a^2+T*a^2 ≤ 2*T*H*a^2*d.s^(3/4:ℝ) by
    linarith only [mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ T*a^2)]).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
