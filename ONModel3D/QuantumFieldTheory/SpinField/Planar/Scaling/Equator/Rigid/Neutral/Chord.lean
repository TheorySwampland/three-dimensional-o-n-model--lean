module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Surface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A pair on the first axis has prescribed radial product. A chord
of length t in the perpendicular plane has both endpoints on the
reciprocal sphere, so the four radii have product one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Filter QFTInfra.Foundation
open scoped Topology

theorem chord {s : ℝ} (hs : 0 < s) :
    ∃ (x : Config 2 2) (a : Point 2) (b : ℝ → Point 2),
      Function.Injective x ∧ FirstZero.Ball.Away x ∧ size x = s ∧
      (∀ i, a ≠ x i) ∧ radius a = (Real.sqrt s)⁻¹ ∧ Tendsto b (𝓝[>] 0) (𝓝 a) ∧
      ∀ᶠ t in 𝓝[>] 0, radius (b t) = (Real.sqrt s)⁻¹ ∧ radius (a - b t) = t := by
  let p := Real.sqrt s
  have hp : 0 < p := Real.sqrt_pos.mpr hs
  let r := p⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  let x : Config 2 2 := ![![p,0,0],![-p,0,0]]
  let a : Point 2 := ![0,r,0]
  let d (t : ℝ) := t^2 / (2*r)
  let b (t : ℝ) : Point 2 := ![0,r - d t,Real.sqrt (t^2 - (d t)^2)]
  have hb : Continuous b := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp [b,d] <;> fun_prop
  have hb0 : b 0 = a := by simp [a,b,d]
  refine ⟨x,a,b,Matrix.injective_pair_iff_ne.mpr ?_,?_,?_,?_,?_,?_,?_⟩
  · intro he
    have h : p = -p := congrFun he 0
    exact (neg_lt_self hp).ne h.symm
  · intro i he
    have hh := congrFun he 0
    fin_cases i <;> simp [x,hp.ne'] at hh
  · simp [size,x,radius,Fin.sum_univ_succ,← sq,p,Real.sq_sqrt hs.le]
  · intro i he
    have hh := congrFun he 1
    fin_cases i <;> simp [x,a,hr.ne'] at hh
  · simpa [radius,a,Fin.sum_univ_succ,Real.sqrt_sq hr.le] using (show r = p⁻¹ from rfl)
  · rw [← hb0]
    exact (hb.tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < 2*r from by positivity))] with t ht ht'
  change 0 < t at ht
  change t < 2*r at ht'
  have hd : d t ≤ t := (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
    (by rw [sq]; exact mul_le_mul_of_nonneg_left ht'.le ht.le)
  have hq : 0 ≤ t^2 - (d t)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by unfold d; positivity) hd 2)
  constructor
  · change radius (b t) = r
    simp only [radius,b,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,Real.sq_sqrt hq]
    rw [show (r - d t)^2 + (t^2 - (d t)^2) = r^2 by unfold d; field_simp; ring,
      Real.sqrt_sq hr.le]
  simp [radius,a,b,Pi.sub_apply,Fin.sum_univ_succ,Real.sq_sqrt hq,Real.sqrt_sq ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
