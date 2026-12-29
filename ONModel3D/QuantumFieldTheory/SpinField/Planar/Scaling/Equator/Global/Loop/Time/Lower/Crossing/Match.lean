module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control the difference of the two analytic functions throughout a half-rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Real
open scoped Topology

variable {A B M d w H : ℝ} {z : ℂ}
variable {f g h : ℂ → ℂ}

/-- A holomorphic continuation and its bounded ordered expression on one side. -/
structure Match (A B d H : ℝ) (f g : ℂ → ℂ) : Prop where
  pos : 0 < A
  nonneg : 0 ≤ B
  width : 0 < d
  height : 2*d ≤ H
  scale : 1 ≤ A*d^2
  continuous : ContinuousOn f (box (-d) d H)
  holomorphic : DifferentiableOn ℂ f (core (-d) d H)
  growth : ∀ z ∈ box (-d) d H, ‖f z‖ ≤ B * exp (A*d^2)
  cont : ContinuousOn g (box 0 d H)
  hol : DifferentiableOn ℂ g (core 0 d H)
  bound : ∀ z ∈ box 0 d H, ‖g z‖ ≤ B
  edge : ∀ z ∈ box 0 d H, z.re = d → ‖f z - g z‖ ≤ B * exp (-(2*A*d^2))

def AxisBound (A M H : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z.re = 0 → |z.im| ≤ H → ‖f z‖ * ‖tilt A 0 z‖ ≤ M

theorem AxisBound.reflect (ha : AxisBound A M H f) :
    AxisBound A M H (fun z => f (-z)) := by
  intro z hr hi
  have h := ha (-z) (by simpa) (by simpa)
  simpa [tilt_norm] using h

theorem cap_sq (hd : 0 < d) (hH : 2*d ≤ H) (hz : |z.im| = H) :
    4*d^2 ≤ z.im^2 := by
  have he : (2*d)^2 ≤ |z.im|^2 :=
    pow_le_pow_left₀ (by positivity) (hH.trans_eq hz.symm) 2
  rw [sq_abs] at he
  nlinarith only [he]

theorem Match.compare (m : Match A B d H f g) (hm : 0 ≤ M) (ha : AxisBound A M H f) :
    ∀ z ∈ box 0 d H, ‖f z - g z‖ * ‖tilt A 0 z‖ ≤
      (M+2*B) * exp (-(A*(d*z.re))) := by
  have hd := m.width
  have hA := m.pos
  have hB := m.nonneg
  have hH := m.height
  have hbox : box 0 d H ⊆ box (-d) d H :=
    fun _ h => ⟨(neg_nonpos.mpr hd.le).trans h.1,h.2⟩
  have hcore : core 0 d H ⊆ core (-d) d H :=
    fun _ h => ⟨(neg_nonpos.mpr hd.le).trans_lt h.1,h.2⟩
  have hb (z : ℂ) (hz : z ∈ box 0 d H)
      (he : z.re = 0 ∨ z.re = d ∨ |z.im| = H) :
      ‖(f z - g z) * tilt A d z‖ ≤ M+2*B := by
    rw [norm_mul]
    rcases he with he|he|he
    · rw [tilt_split,he,mul_zero,mul_zero,exp_zero,mul_one]
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
      rw [add_mul]
      have h := mul_le_of_le_one_right (norm_nonneg (g z)) (axis_weight hA.le he)
      linarith only [h,ha _ he hz.2.2,m.bound z hz,hB]
    · refine (edge_weight hA.le hB ?_ ?_ (m.edge z hz he)).trans ?_
      · rw [he]
      · rw [he,sq]
      · linarith
    · have hz₂ : z.re^2 ≤ d^2 := pow_le_pow_left₀ hz.1 hz.2.1 2
      have hb₂ : d*z.re ≤ d^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hz.2.1 hd.le
      have hcap := cap_sq hd hH he
      refine (cap_weight hA.le (show 0 ≤ 2*B by positivity) hz₂ hb₂ hcap ?_).trans
        (le_add_of_nonneg_left hm)
      have hs : B ≤ B * exp (A*d^2) :=
        le_mul_of_one_le_right hB (one_le_exp_iff.mpr (by positivity))
      linarith only [norm_sub_le (f z) (g z),m.bound z hz,hs,m.growth z (hbox hz)]
  have hc := ((m.continuous.mono hbox).sub m.cont).mul (tilt_diff A d).continuous.continuousOn
  have hh := ((m.holomorphic.mono hcore).sub m.hol).mul (tilt_diff A d).differentiableOn
  intro z hz
  have h := box_bound hd (by linarith : 0 < H) (by positivity) hc hh hb z hz
  exact tilt_reduce (by simpa only [Pi.mul_apply,Pi.sub_apply,norm_mul] using h)

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
