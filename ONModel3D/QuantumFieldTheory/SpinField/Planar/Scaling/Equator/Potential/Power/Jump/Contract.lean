module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Jump.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the half-aperture estimate leaves at most three
quarters of the original excess on the right. The argument allows
signed readings with no finite lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power.Jump

variable {M U : ℝ → ℝ → ℝ → ℝ} {B p s : ℝ}

/-- The measured dyadic jump, with both readings at the same radii. -/
def cost (U : ℝ → ℝ → ℝ → ℝ) (p b x y : ℝ) :=
  ∫ r, U (b * r) x y - U (b * r / 2) x y ∂law p

theorem contract (h : Sector M U B) (hp : 0 < p) (hp' : p ≤ 1/2) (hi : Inner M (law p) B)
    (hs : Real.exp s ≤ B) (x y : ℝ) :
    read p (fun u => U u x y) s - read p (fun u => M u x y) s ≤
      4 * cost U p (Real.exp s) x y := by
  let D u := U u x y - M u x y
  let t := s - Real.log 2
  have e : Real.exp t = Real.exp s / 2 := by
    rw [show t = s - Real.log 2 from rfl, Real.exp_sub, Real.exp_log zero_lt_two]
  have hv : Real.exp s ∈ Ioc 0 B := ⟨Real.exp_pos _, hs⟩
  have hw : Real.exp t ∈ Ioc 0 B :=
    ⟨Real.exp_pos _, e.le.trans ((half_le_self hv.1.le).trans hs)⟩
  have h₁ := integrable h hp hi hv x y
  have h₂ := integrable h hp hi hw x y
  have hu : Integrable (fun r => D (Real.exp s * r)) (law p) :=
    h₁.sub (hi.integrable _ hv x y)
  have ht : Integrable (fun r => D (Real.exp t * r)) (law p) :=
    h₂.sub (hi.integrable _ hw x y)
  have hd : read p D t ≤ 3/2 * read p D s := by
    exact dilation hp hp' s D (fun u uh => sub_nonneg.mpr
      (h.lower ⟨uh.1, uh.2.trans hs⟩ x y)) hu
  have he (r : ℝ) : Real.exp t * r = Real.exp s * r / 2 := by rw [e]; ring
  have hj : Integrable (fun r => U (Real.exp s * r) x y - U (Real.exp s * r / 2) x y)
      (law p) := by
    simp_rw [← he]
    exact h₁.sub h₂
  have hk : read p D s ≤ cost U p (Real.exp s) x y + 1/2 * read p D t := by
    unfold read cost
    rw [← integral_const_mul, ← integral_add hj (ht.const_mul (1/2))]
    apply integral_mono_ae hu (hj.add (ht.const_mul (1/2)))
    filter_upwards [support p] with r hr
    rw [Pi.add_apply, he]
    exact half h ⟨mul_pos hv.1 hr.1, (mul_le_of_le_one_right hv.1.le hr.2).trans hs⟩ x y
  have hh : read p (fun u => U u x y) s - read p (fun u => M u x y) s = read p D s := by
    unfold read D
    rw [integral_sub h₁ (hi.integrable _ hv x y)]
  rw [hh]
  linarith only [hd, hk]

end Power.Jump

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
