module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each chosen pivot is close to both shoulder frames. Its
vertical coordinate relative to either one is quadratic because
the two normals differ by less than the frame scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Real Set Biarc
open scoped RealInnerProductSpace

structure Near (f i : Frame) (L e : ℝ) : Prop where
  length : L ∈ Ioc (0:ℝ) (1/10^80)
  sign : |e| = 1
  base : ‖i.base-f.base‖ ≤ L/29
  normal : ‖i.normal-f.normal‖ ≤ 10^12*L
  tangent : ‖i.tangent-e • f.tangent‖ ≤ 10^12*L
  height : |⟪f.normal,i.base⟫| ≤ 10^21*L^2

variable {f k i : Frame} {h L a b e r : ℝ} {s : Support}

theorem near_of_choice (g : Choice k i a b (0-e*(L/32)) L e)
    (hb : k.base = f.base) (hn : ‖k.normal-f.normal‖ ≤ L)
    (ht : ‖k.tangent-f.tangent‖ ≤ L) : Near f i L e := by
  have hp := g.length.1
  have hd : ‖i.base-k.base‖ ≤ L/29 := by
    have hh := (Tent.near_pivot (z := k.base) g (by
      rw [center,zero_smul,add_zero,sub_self,norm_zero]
      positivity)).1
    rw [norm_sub_rev] at hh
    exact hh.le
  refine ⟨g.length,g.sign,hb ▸ hd,?_,?_,?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ k.normal _).trans ?_
    linarith only [g.normal,hn,hp]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (e • k.tangent) _).trans ?_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,g.sign,one_mul]
    linarith only [g.tangent,ht,hp]
  have hh := (abs_real_inner_le_norm (k.normal-f.normal) (i.base-k.base)).trans
    (mul_le_mul hn hd (norm_nonneg _) hp.le)
  have hj : ⟪f.normal,k.base⟫ = 0 := by rw [hb,f.nb]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,k.nb,hj,sub_zero,sub_zero] at hh
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp g.height).1,
    (abs_le.mp g.height).2,(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg L])

theorem near_self (g : Choice f i a b (0-e*(L/32)) L e) : Near f i L e :=
  near_of_choice g rfl (by rw [sub_self,norm_zero]; exact g.length.1.le)
    (by rw [sub_self,norm_zero]; exact g.length.1.le)

namespace Near

variable (g : Near f i L e) (p : s.Form f L a)
include g p

theorem radial : |s.radial i-2*a| ≤ 100*L := by
  have hi := (abs_real_inner_le_norm s.pole (i.base-f.base)).trans
    (mul_le_mul p.bounds g.base (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,p.base] at hi
  rw [Support.radial,show s.cut+⟪s.pole,i.base⟫-2*a = (s.cut-a)+(⟪s.pole,i.base⟫-a) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hi,p.offset,g.length.1])

theorem origin : |s.score i.base| ≤ L/1000 := by
  obtain ⟨v,hv,he⟩ := p.angle
  have ht := abs_real_inner_le_norm f.tangent (i.base-f.base)
  rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at ht
  have ht' := mul_le_mul hv (ht.trans g.base) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ht'
  have hd := f.score_chord a i.norm_base
  have hb := mul_le_mul p.bend (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) g.base 2) zero_le_two) (by positivity) (by norm_num)
  rw [← abs_of_nonneg (by positivity : 0 ≤ ‖i.base-f.base‖^2/2),← abs_mul] at hb
  have hh : s.score i.base = (s.cut-a) + a*(‖i.base-f.base‖^2/2) -
      ⟪f.normal,i.base⟫ - v*⟪f.tangent,i.base⟫ := by
    rw [Support.score,he,inner_add_left,real_inner_smul_left]
    unfold Frame.score at hd
    linarith only [hd]
  rw [hh]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp ht').1,(abs_le.mp ht').2,(abs_le.mp p.offset).1,(abs_le.mp p.offset).2,
    (abs_le.mp g.height).1,(abs_le.mp g.height).2,
    mul_le_mul_of_nonneg_right g.length.2 g.length.1.le,g.length.1])

theorem visible (hr : r ∈ Icc L (1/10^22)) (ha : 1/2 ≤ |a|) :
    s.Visible i r := by
  have hi := (abs_real_inner_le_norm s.pole (i.normal-f.normal)).trans
    (mul_le_mul p.bounds g.normal (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,p.normal] at hi
  have ht := (abs_real_inner_le_norm s.pole (i.tangent-e • f.tangent)).trans
    (mul_le_mul p.bounds g.tangent (norm_nonneg _) (by norm_num))
  rw [inner_sub_right,real_inner_smul_right] at ht
  have hu := abs_add_le (⟪s.pole,i.tangent⟫ - e*⟪s.pole,f.tangent⟫) (e*⟪s.pole,f.tangent⟫)
  rw [sub_add_cancel,abs_mul,g.sign,one_mul] at hu
  have hv := abs_add_le (s.radial i-2*a) (2*a)
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hv
  refine ⟨⟨g.length.1.trans_le hr.1,hr.2⟩,?_,?_,?_,
    (g.origin p).trans (by linarith only [hr.1]),?_⟩
  · unfold Support.vertical
    linarith only [(abs_le.mp hi).1,g.length.2]
  · linarith only [hv,g.radial p,p.bend,g.length.2]
  · unfold Support.horizontal
    linarith only [hu,ht,p.tangent,g.length.2]
  intro he
  have hh := g.radial p
  rw [he,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith only [ha,hh,g.length.2]

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
