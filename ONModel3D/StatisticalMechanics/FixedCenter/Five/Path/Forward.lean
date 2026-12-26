module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Variation

/-! One-sided transport is tested by increasing functions with coordinate increments bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

def length (w z : V → ℝ) := ∑ i, max (w i - z i) 0

def Forward (U : (V → ℝ) → ℝ) : Prop := ∀ w z, U w - U z ≤ length w z

theorem Forward.mono (h : Forward U) : Monotone U := by
  intro w z hw
  have hz := h w z
  rw [length,sum_eq_zero (fun i _ => max_eq_right (sub_nonpos.mpr (hw i)))] at hz
  exact sub_nonpos.mp hz

theorem Forward.tilt (h : Forward U) (w z : V → ℝ) :
    (∑ i, w i) + U z ≤ (∑ i, (w ⊔ z) i) + U (w ⊓ z) := by
  have he := h z (w ⊓ z)
  have h₁ : length z (w ⊓ z) = (∑ i, (w ⊔ z) i) - ∑ i, w i := by
    rw [length,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.inf_apply,Pi.sup_apply]
    rcases le_total (w i) (z i) with ha|ha
    · rw [sup_eq_right.mpr ha,inf_eq_left.mpr ha,max_eq_left (by linarith)]
    rw [sup_eq_left.mpr ha,inf_eq_right.mpr ha]
    simp
  linarith

def bias (u v : E → V) (J : E → ℝ) (d : V → ℝ) (a : ℝ) (U : (V → ℝ) → ℝ) (w : V → ℝ) :=
  base u v J d w * Real.exp (a * U w)

theorem bias_weight (u v : E → V) (J : E → ℝ) (d : V → ℝ) (a : ℝ) (hc : Continuous U) :
    Weight d (bias u v J d a U) :=
  ⟨(base_weight u v J d).cont.mul (continuous_const.mul hc).rexp,
    fun w hw => mul_pos ((base_weight u v J d).pos w hw) (Real.exp_pos _)⟩

theorem Forward.cross (h : Forward U) (ha : 0 ≤ a) (u v : E → V) (hJ : ∀ e, 0 ≤ J e)
    (d : V → ℝ) : Cross (Set.Icc 0 d) (force u v J d a) (bias u v J d a U) := by
  intro w _ z _
  have hb (x) : 0 ≤ base u v J d x :=
    mul_nonneg (tableSum_pos _).le (tableSum_pos _).le
  rw [force,bias,force,bias,mul_mul_mul_comm,mul_mul_mul_comm (base u v J d (w ⊔ z)),
    ← Real.exp_add,← Real.exp_add,← mul_add,← mul_add]
  exact mul_le_mul (base_lattice u v hJ d w z)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.tilt w z) ha)) (Real.exp_pos _).le
    (mul_nonneg (hb _) (hb _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
