module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same coefficient estimates apply to true arcs and to
slightly tilted clipping arcs. Their offsets need only be small
relative to the local frame, whereas the angle bound is absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Biarc
open scoped RealInnerProductSpace

namespace Support

def tilted (f : Frame) (a u δ : ℝ) : Support := ⟨f.pole a + u • f.tangent,a+δ⟩

structure Form (p : Support) (f : Frame) (L a : ℝ) : Prop where
  bend : |a| ≤ 20
  angle : ∃ u : ℝ, |u| ≤ 1/10^24 ∧ p.pole = f.pole a + u • f.tangent
  offset : |p.cut-a| ≤ L/10^14

variable {f k : Frame} {p : Support} {L a u δ x y b c e r : ℝ}

theorem based_form (f : Frame) (ha : |a| ≤ 11) (hL : 0 ≤ L) : (based f a).Form f L a :=
  ⟨ha.trans (by norm_num),⟨0,by norm_num,by simp [based]⟩,
    by simp only [based,sub_self,abs_zero]; positivity⟩

theorem tilted_form (f : Frame) (ha : |a| ≤ 20) (hu : |u| ≤ 1/10^24)
    (hδ : |δ| ≤ L/10^14) : (tilted f a u δ).Form f L a :=
  ⟨ha,⟨u,hu,rfl⟩,by simpa only [tilted,add_sub_cancel_left] using hδ⟩

namespace Form

variable (h : p.Form f L a)
include h

theorem bounds : ‖p.pole‖ ≤ 22 := by
  obtain ⟨v,hv,he⟩ := h.angle
  rw [he,Frame.pole]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    f.norm_normal,f.norm_base,f.norm_tangent]
  linarith only [hv,h.bend]

theorem base : ⟪p.pole,f.base⟫ = a := by
  obtain ⟨v,_,he⟩ := h.angle
  rw [he,Frame.pole,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,f.bb,f.tb,f.nb]
  ring

theorem normal : ⟪p.pole,f.normal⟫ = 1 := by
  obtain ⟨v,_,he⟩ := h.angle
  rw [he,Frame.pole,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,f.nn,f.tn,f.bn]
  ring

theorem tangent : |⟪p.pole,f.tangent⟫| ≤ 1/10^24 := by
  obtain ⟨v,hv,he⟩ := h.angle
  rw [he,Frame.pole,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,f.nt,f.tt,f.bt, mul_zero,mul_one,zero_add,zero_add]
  exact hv

theorem cut_bound (hl : L ≤ 1) : |p.cut| ≤ 21 := by
  have hi := abs_add_le (p.cut-a) a
  rw [sub_add_cancel] at hi
  linarith only [hi,h.bend,h.offset,hl]

theorem upright (hl : L ≤ 1) (hf : ‖f.normal-triple 0 1 0‖ ≤ 1/100) : p.Upright := by
  have hi := abs_real_inner_le_norm p.pole (f.normal-triple 0 1 0)
  rw [inner_sub_right,h.normal] at hi
  have he : ⟪p.pole,triple 0 1 0⟫ = p.pole 1 := by
    rw [dot,Matrix.vec3_dotProduct]
    change p.pole 0*0 + p.pole 1*1 + p.pole 2*0 = _
    ring
  rw [he] at hi
  exact ⟨by linarith only [(abs_le.mp hi).2,mul_le_mul h.bounds hf (norm_nonneg _) (by norm_num)],
    (abs_add_le _ _).trans (by linarith only [h.cut_bound hl,component p.pole 0,h.bounds])⟩

variable (hk : Choice f k b c y L e)
include hk

theorem radial_error : |p.radial k-2*a| ≤ 10^11*L := by
  have hi := (abs_real_inner_le_norm p.pole (k.base-f.base)).trans
    (mul_le_mul h.bounds hk.base (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,h.base] at hi
  rw [radial,show p.cut+⟪p.pole,k.base⟫-2*a = (p.cut-a)+(⟪p.pole,k.base⟫-a) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hi,h.offset,hk.length.1])

theorem origin_bound : |p.score k.base| ≤ L/1000 := by
  obtain ⟨v,hv,he⟩ := h.angle
  have ht := abs_real_inner_le_norm f.tangent (k.base-f.base)
  rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at ht
  have ht' := mul_le_mul hv (ht.trans hk.base) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht'
  have hd := f.score_chord a k.norm_base
  have hb := mul_le_mul h.bend (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hk.base 2) zero_le_two) (by positivity) (by norm_num)
  rw [← abs_of_nonneg (by positivity : 0 ≤ ‖k.base-f.base‖^2/2),← abs_mul] at hb
  have hh : p.score k.base = (p.cut-a) + a*(‖k.base-f.base‖^2/2) -
      ⟪f.normal,k.base⟫ - v*⟪f.tangent,k.base⟫ := by
    rw [score,he,inner_add_left,real_inner_smul_left]
    unfold Frame.score at hd
    linarith only [hd]
  rw [hh]
  rcases abs_le.mp hb with ⟨h₁,h₂⟩
  rcases abs_le.mp ht' with ⟨h₃,h₄⟩
  rcases abs_le.mp h.offset with ⟨h₅,h₆⟩
  rcases abs_le.mp hk.height with ⟨h₇,h₈⟩
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,
    mul_le_mul_of_nonneg_right hk.length.2 hk.length.1.le,hk.length.1])

theorem visible (hr : r ∈ Icc L (1/10^22)) (ho : p.radial k ≠ 0) :
    p.Visible k r := by
  have hi := (abs_real_inner_le_norm p.pole (k.normal-f.normal)).trans
    (mul_le_mul h.bounds hk.normal (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,h.normal] at hi
  have ht := (abs_real_inner_le_norm p.pole (k.tangent-e • f.tangent)).trans
    (mul_le_mul h.bounds hk.tangent (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,real_inner_smul_right] at ht
  have hu := abs_add_le (⟪p.pole,k.tangent⟫ - e*⟪p.pole,f.tangent⟫) (e*⟪p.pole,f.tangent⟫)
  rw [sub_add_cancel,abs_mul,hk.sign,one_mul] at hu
  have hv := abs_add_le (p.radial k - 2*a) (2*a)
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hv
  refine ⟨⟨hk.length.1.trans_le hr.1,hr.2⟩,?_,?_,?_,
    (h.origin_bound hk).trans (by linarith only [hr.1]),ho⟩
  · unfold vertical
    linarith only [(abs_le.mp hi).1,hk.length.2]
  · linarith only [hv,h.radial_error hk,h.bend,hk.length.2]
  unfold horizontal
  linarith only [hu,ht,h.tangent,hk.length.2]

end Form
end Support

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
