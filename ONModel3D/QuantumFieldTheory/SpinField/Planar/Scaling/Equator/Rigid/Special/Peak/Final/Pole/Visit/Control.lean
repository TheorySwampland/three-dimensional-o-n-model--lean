module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.General
import Mathlib.Tactic.Linarith

/-! Absorb the moving-frame comparison into the required affine and large-curvature bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Real Set MeasureTheory

theorem price {x s : ℝ} (hx : 0 ≤ x) (hs : exp (-(2*x)) ≤ s) :
    exp (-(4*x)) ≤ s^(7/4:ℝ) := by
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hs (by norm_num))
  rw [← exp_mul,exp_le_exp]
  linarith only [hx]

theorem control {C D U K x c : ℝ} {f m : ℝ → ℝ}
    (hf : Measurable f) (hx : 2 ≤ x) (hc : c ∈ Icc (1:ℝ) 3)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hk : C+3*D+3*U ≤ K)
    (he : ∀ s ∈ Peak.Exchange.band (2*x), |f s-c*m s| ≤ C*exp (-(4*x)))
    (hb : ∀ s, |m s| ≤ U)
    (ha : ∃ a b : ℝ, |a| ≤ D ∧ |b| ≤ D ∧ ∀ s ∈ Icc (exp (-(2*x))) 1,
      |m s-(a+b*s)| ≤ D*s^(7/4:ℝ)) :
    Peak.Curvature.Controlled K (2*x) f := by
  obtain ⟨a,b,ha,hb',hm⟩ := ha
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have h₁ : 2 ≤ exp (2*x) := by linarith only [add_one_le_exp (2*x),hx]
  have hp : |c| ≤ 3 := by rw [abs_of_nonneg (zero_le_one.trans hc.1)]; exact hc.2
  have h₀ : 3*D ≤ K := by linarith only [hk,hC,hU]
  refine ⟨c*a,c*b,hf,h₁,?_,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hp ha (abs_nonneg _) (by norm_num)).trans h₀
  · rw [abs_mul]
    exact (mul_le_mul hp hb' (abs_nonneg _) (by norm_num)).trans h₀
  · intro s hs
    have hu := he s ⟨hs.1,hs.2.trans (one_le_two.trans h₁)⟩
    have ho := hu.trans (mul_le_mul_of_nonneg_left (price hx₀ hs.1) hC)
    rw [mul_assoc c b,← mul_add]
    refine (abs_sub_le _ (c*m s) _).trans ?_
    rw [← mul_sub,abs_mul]
    refine (add_le_add ho (mul_le_mul hp (hm s hs) (abs_nonneg _) (by norm_num))).trans ?_
    have hs₀ := (exp_pos _).le.trans hs.1
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk,hU]) (rpow_nonneg hs₀ _)
  intro s hs
  have hu := he s ⟨(exp_le_one_iff.mpr (by linarith only [hx])).trans hs.1,hs.2⟩
  have ho := hu.trans (mul_le_of_le_one_right hC (exp_le_one_iff.mpr (by linarith only [hx])))
  have hv : |c*m s| ≤ 3*U := by rw [abs_mul]; exact mul_le_mul hp (hb _) (abs_nonneg _) (by norm_num)
  have hs₀ : 0 ≤ K := by linarith only [hk,hC,hD,hU]
  have hv' : |f s| ≤ C+3*U := by
    simpa only [sub_add_cancel] using (abs_add_le (f s-c*m s) (c*m s)).trans (add_le_add ho hv)
  exact hv'.trans ((show C+3*U ≤ K by linarith only [hk,hD]).trans
    (le_mul_of_one_le_right hs₀ hs.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
