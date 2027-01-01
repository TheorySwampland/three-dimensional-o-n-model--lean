module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Meter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Blend the two local weights and the screened estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


variable {a κ U Q Y H M : ℝ} {c x : Point 2}

structure Band (k m : ℕ) (C ε U P ρ L : ℝ) (c x : Point 2) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  base : 0 ≤ U
  narrow : ρ ∈ Ioc (0:ℝ) 1
  size : 1 ≤ L
  center : Polar.Small f (U*exp (-(11/5)*(-log ρ)+(-3-ε)*log (depth c)))
  support : Polar.Small f (U*exp (-(11/5)*(-log ρ)+C*log (depth c)-(5/2)*log (depth x)))
  shield : ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L →
    Polar.Small f (U*(depth c*depth x)^C/min (depth x) L^(7*m))
  high : Polar.High k f (U*exp (P*profile ρ c x))

theorem band (q : Choice C ε P t k) (hb : 0 < B)
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hY : 1 ≤ Y) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (hL : 1 ≤ L) (hc : C+P ≤ Q) (hy : Y ≤ Q) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ y, ‖y‖ ≤ 1 → Price (7*m) C K ε κ a B ρ L c x (f y))
    (hd : Polar.High k f (measure a B κ H L Y * exp (P*profile ρ c x))) :
    Band k m C ε (measure a B κ (K+H) L Q) P ρ L c x f := by
  have hf' := zero_le_one.trans hH
  have hk := zero_le_one.trans hK
  have hu := measure_mono (a := a) (κ := κ) hb hk (le_add_of_nonneg_right hf') hL
    q.large (show C ≤ Q by linarith only [hc,q.cost])
  have hv := measure_mono (a := a) (κ := κ) hb hf' (le_add_of_nonneg_left hk) hL hY hy
  refine ⟨hf,(measure_nonneg a hb κ hk hL q.large).trans hu,hr,hL,
    small_mono (first hg hr) (mul_le_mul_of_nonneg_right hu (exp_pos _).le),
    small_mono (second hg hr) (mul_le_mul_of_nonneg_right hu (exp_pos _).le),?_,
    high_mono hd (mul_le_mul_of_nonneg_right hv (exp_pos _).le)⟩
  rintro rfl ht
  exact small_mono (third hg ht) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (rpow_nonneg (mul_pos (depth_pos c) (depth_pos x)).le _))
    (pow_nonneg (le_min (depth_pos x).le (zero_le_one.trans hL)) _))

theorem blend (q : Choice C ε P t k) (h : Samples k E A) (ha : 1 ≤ A)
    (he : Band k m C ε U P ρ L c x f) (hq : C+P ≤ Q) (hn : n ≤ 6)
    (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    let d := |iteratedFDeriv ℝ n f 0 v|
    d ≤ 2*A*U*ρ^(21/10:ℝ)*(depth c)^(-3-ε/2) ∧
    d ≤ 2*A*U*ρ^(21/10:ℝ)*(depth c)^Q*(depth x)^(-(12/5:ℝ)) ∧
    (ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L →
      d ≤ 2*A*U*ρ^(21/10:ℝ)*(depth c*depth x)^Q/min (depth x) L^m) := by
  intro d
  have hr := he.narrow.1
  have hU := he.base
  have hA := zero_le_one.trans ha
  obtain ⟨u,w⟩ := bounds h ha hU q (neg_nonneg.mpr (log_nonpos hr.le he.narrow.2))
    (log_nonneg (depth_one c)) (log_nonneg (depth_one x)) he.smooth he.center he.support he.high hn v hv
  refine ⟨u.trans_eq ?_,w.trans ?_,?_⟩
  · rw [exp_add,rpow_def_of_pos hr,rpow_def_of_pos (depth_pos c)]
    ring_nf
  · refine le_trans (b := 2*A*U*ρ^(21/10:ℝ)*(depth c)^(C+1)*(depth x)^(-(12/5:ℝ)))
      (le_of_eq ?_) ?_
    · rw [sub_eq_add_neg,exp_add,exp_add,rpow_def_of_pos hr,rpow_def_of_pos (depth_pos c),
        rpow_def_of_pos (depth_pos x)]
      ring_nf
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (depth_one _) (by linarith only [hq,q.cost]))
      (by positivity)) (rpow_nonneg (depth_pos _).le _)
  rintro rfl hs
  rw [one_rpow,mul_one]
  refine (shield_price h ha hU q c x he.size he.smooth (he.shield rfl hs) he.high hn v hv).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (depth_one _) (depth_one _))
      hq) (by positivity)) (pow_nonneg (le_min (depth_pos _).le (zero_le_one.trans he.size)) _)

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
