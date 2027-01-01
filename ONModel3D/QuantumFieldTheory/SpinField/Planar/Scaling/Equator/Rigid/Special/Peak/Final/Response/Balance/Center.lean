module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Form the two weighted estimates in logarithmic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


def Samples (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℝ) :=
  ∀ {f : E → ℝ} {B D h : ℝ}, ContDiff ℝ ∞ f →
    Polar.Small f B → Polar.High k f D → h ∈ Ioc (0:ℝ) 1 → ∀ j ≤ 6, ∀ v : Fin j → E,
    (∀ i, ‖v i‖ ≤ 1) → |iteratedFDeriv ℝ j f 0 v| * h^6 ≤ A * (B+h^k*D)

theorem combine (h : Samples k E A) (ha : 1 ≤ A) (hb : 0 ≤ B) (ht : t ≤ 0)
    (he : α ≤ z+t*6) (hd : t*k + β ≤ z+t*6)
    (hf : ContDiff ℝ ∞ f) (hu : Polar.Small f (B*exp α)) (hv : Polar.High k f (B*exp β))
    (hn : n ≤ 6) (v : Fin n → E) (hw : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n f 0 v| ≤ 2*A*B*exp z := by
  have h₀ := zero_le_one.trans ha
  have hr := h hf hu hv ⟨exp_pos t,exp_le_one_iff.mpr ht⟩ n hn v hw
  refine le_of_mul_le_mul_right (hr.trans ?_) (by positivity : 0 < (exp t)^6)
  rw [← Real.exp_natCast_mul k,← Real.exp_natCast_mul 6]
  have h₁ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hb
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) hb
  rw [exp_add,exp_add,mul_comm t (k:ℝ)] at h₂
  rw [exp_add] at h₁
  rw [mul_left_comm (exp ((k:ℝ)*t)) B]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) h₀).trans_eq ?_
  push_cast
  rw [mul_comm t 6]
  ring

theorem bounds (h : Samples k E A) (ha : 1 ≤ A) (hb : 0 ≤ B)
    (q : Choice C ε P t k) {b c y : ℝ} (hu : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hf : ContDiff ℝ ∞ f)
    (hl : Polar.Small f (B*exp (-(11/5)*b+(-3-ε)*c)))
    (hr : Polar.Small f (B*exp (-(11/5)*b+C*c-(5/2)*y)))
    (hv : Polar.High k f (B*exp (P*(b+c+y))))
    (hn : n ≤ 6) (v : Fin n → E) (hw : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n f 0 v| ≤ 2*A*B*exp (-(21/10)*b+(-3-ε/2)*c) ∧
      |iteratedFDeriv ℝ n f 0 v| ≤ 2*A*B*exp (-(21/10)*b+(C+1)*c-(12/5)*y) := by
  have hz : 0 ≤ b+c+y := by positivity
  have hd := q.ratio hz
  have ht := neg_nonpos.mpr (mul_nonneg q.positive.le hz)
  rw [← neg_mul] at ht
  have hh := mul_le_mul_of_nonneg_right q.small hz
  have hh' := mul_le_mul_of_nonneg_right q.large hc
  have h₁ := combine h ha hb ht (q.x hu hc hy)
    (by linarith only [hd,hh,hu,hc,hy,hh']) hf hr hv hn v hw
  refine ⟨?_,h₁⟩
  rcases le_total y ((C+10)*c) with hs|hs
  · exact combine h ha hb ht (q.center hu hc hs)
      (by linarith only [hd,hh,hu,hc,hy,mul_le_mul_of_nonneg_right q.fine.2 hc])
      hf hl hv hn v hw
  exact h₁.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (q.center_far hc hs))
    (by positivity))

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
