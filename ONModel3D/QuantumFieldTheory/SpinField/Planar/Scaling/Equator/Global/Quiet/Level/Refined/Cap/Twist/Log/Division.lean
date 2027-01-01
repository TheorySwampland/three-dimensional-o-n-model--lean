module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Period
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Divide an entire periodic function by the exponential difference
at every translate of the origin. The half-exponential multiplier
makes the resulting entire function antiperiodic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Complex Filter
open scoped Topology

variable {F : ℂ → ℂ} {z : ℂ}

local notation "τ" => (2 * (Real.pi:ℂ) * I : ℂ)

def ratio (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if exp z = 1 then deriv F z else (F z - F 0) / (exp z - 1)

theorem root (hp : Function.Periodic F τ) (hz : exp z = 1) : F z = F 0 := by
  obtain ⟨n,rfl⟩ := Complex.exp_eq_one_iff.mp hz
  simpa only [zero_add,zsmul_eq_mul] using hp.zsmul n 0

private theorem slope (hd : Differentiable ℂ F) (z : ℂ) :
    Differentiable ℂ (dslope F z) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (Filter.univ_mem :
    Set.univ ∈ 𝓝 z)).mpr hd.differentiableOn)

theorem entire (hd : Differentiable ℂ F) (hp : Function.Periodic F τ) :
    Differentiable ℂ (ratio F) := by
  intro z
  by_cases hz : exp z = 1
  · have hn : dslope exp z z ≠ 0 := by rw [dslope_same,Complex.deriv_exp]; exact exp_ne_zero _
    have he := slope differentiable_exp z
    refine (((slope hd z) z).div (he z) hn).congr_of_eventuallyEq ?_
    filter_upwards [he.continuous.continuousAt.eventually_ne hn] with w hw
    by_cases h : w = z
    · subst w
      simp only [ratio,hz,ite_true,Pi.div_apply,dslope_same,Complex.deriv_exp,div_one]
    rw [dslope_of_ne _ h,slope_def_field,hz] at hw
    have ha : exp w ≠ 1 := fun h' => hw (by rw [h',sub_self,zero_div])
    simp only [ratio,ite_eq_right ha,Pi.div_apply,dslope_of_ne _ h,slope_def_field,
      hz,root hp hz]
    field_simp
  have he : exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  refine (((hd z).sub_const (F 0)).div ((differentiable_exp z).sub_const 1) he).congr_of_eventuallyEq ?_
  filter_upwards [continuous_exp.continuousAt.eventually_ne hz] with w hw
  simp only [ratio,ite_eq_right hw,Pi.div_apply]

def tilted (F : ℂ → ℂ) (z : ℂ) := exp (z/2) * ratio F z

theorem holomorphic (hd : Differentiable ℂ F) (hp : Function.Periodic F τ) :
    Differentiable ℂ (tilted F) :=
  (differentiable_exp.comp (differentiable_id.div_const _)).mul (entire hd hp)

theorem reverse (hp : Function.Periodic F τ) (z : ℂ) :
    tilted F (z+τ) = -tilted F z := by
  have hd : deriv F (z+τ) = deriv F z := by
    rw [← deriv_comp_add_const,show (fun x => F (x + τ)) = F from funext hp]
  rw [tilted,tilted,ratio,ratio,exp_periodic,hp,hd,
    show (z + τ)/2 = z/2 + ↑Real.pi * I by ring,exp_add,exp_pi_mul_I]
  ring

theorem periodic (hp : Function.Periodic F τ) :
    Function.Periodic (tilted F) ((2:ℂ)*(↑(2*Real.pi) : ℂ)*I) := by
  intro z
  rw [show z + (2:ℂ)*↑(2*Real.pi)*I = z+τ+τ by push_cast; ring,
    reverse hp,reverse hp,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
