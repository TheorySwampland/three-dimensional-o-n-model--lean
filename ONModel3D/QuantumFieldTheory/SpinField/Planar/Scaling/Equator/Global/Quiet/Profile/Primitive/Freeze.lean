module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After the final correction, propagate only the scalar bound. The
remaining partial step uses the rough wall comparison. This gives one
primitive simultaneously at all radii and all small positive rates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

variable {p : Control} {ν : Grid.Law} {R M x t r : ℝ} {V : Fin 3 → Observable} {a : ℝ → ℝ}
    {A : Observable}

namespace Data

theorem keep (h : Data p ν R M V a) (hx : x ∈ Icc (-M) (p.c*M))
    (hf : Frozen p ν R M V a A x) : ∃ B ∈ Icc 4 p.C, Frozen p ν R M V a A (x+log B) := by
  have hx' : x ∈ Icc (-M) M :=
    ⟨hx.1,by linarith only [hx.2,p.room h.nonneg,h.nonneg]⟩
  obtain ⟨B,hB,hs⟩ := h.scale x hx'
  have hl : x ≤ x+log B := le_add_of_nonneg_right (log_nonneg (le_trans (by norm_num) hB.1))
  refine ⟨B,hB,hf.1.mono h.positive hl,?_,fun y hy => hf.2.2 y (hl.trans hy)⟩
  have hz : prediction 0 ⌊shell R x⌋₊ ≤ p.C * m (shell R x) (defect R V A) := by
    rw [prediction_zero]
    exact mul_nonneg p.pos.le (m_nonneg ..)
  have hh := h.pay hx' hB hs hf.1 hf.2.1 (Form.zero ..) hz fun r hr =>
    (hf.2.2 x le_rfl r hr).trans (late_budget h.nonneg hx.2 (h.size_pos hr).le hr)
  simpa only [correct,smul_zero,sub_zero] using hh

theorem price_at (h : Data p ν R M V a) (hx : x ∈ Icc (-M) (-(p.c*M)))
    (hf : Frozen p ν R M V a A x) (ht : t ∈ Icc (-(p.c*M)) (p.c*M)) (hr : r ∈ Ioc 0 p.c) :
    prediction A ⌊shell R t⌋₊ ≤ p.cost * budget 3 t r (a r) := by
  obtain ⟨z,hz,hl,hz'⟩ := p.walk (hx.2.trans ht.1) hf fun z hz _ he =>
    h.keep ⟨hx.1.trans hz.1,hz.2.trans ht.2⟩ he
  have hm : z ∈ Icc (-M) M :=
    ⟨hx.1.trans hz.1,by linarith only [hz.2,ht.2,p.room h.nonneg,h.nonneg]⟩
  exact (h.transfer z hm A (hz'.1.read h.positive) t hz.2).trans
    (scalar_finish (h.size_pos hr).le hr hz.2 (by linarith only [hl]) (hz'.2.1 r hr))

theorem construct (h : Data p ν R M V a) :
    ∃ A : Observable, ∀ r ∈ Ioc 0 p.c, Primitive ν V R M p.c p.cost r (a r) A := by
  obtain ⟨x,hx,A,hf⟩ := h.freeze
  have hlog {u : ℝ} (hu : u ∈ Icc (exp (-(p.c*M))) (exp (p.c*M))) :
      log u ∈ Icc (-(p.c*M)) (p.c*M) :=
    ⟨(le_log_iff_exp_le ((exp_pos _).trans_le hu.1)).mpr hu.1,
      (log_le_iff_le_exp ((exp_pos _).trans_le hu.1)).mpr hu.2⟩
  refine ⟨A,fun r hr => ⟨hf.1.scalar,?_,?_,?_⟩⟩
  · intro u hu
    have hp := (exp_pos _).trans_le hu.1
    refine (hf.1.mono h.positive (hx.2.trans (hlog hu).1)).localize.mono ?_
    rw [shell,exp_log hp]
    linarith only [mul_pos hp h.positive]
  · intro u hu
    have hb := h.price_at hx hf (hlog hu) hr
    rw [shell,budget_eq 3 _ _ hr.1.le,exp_log ((exp_pos _).trans_le hu.1)] at hb
    exact hb.trans_eq (by ring)
  intro u hu
  have he := hf.2.2 _ (hx.2.trans (hlog hu).1) r hr
  rw [shell,exp_log ((exp_pos _).trans_le hu.1)] at he
  exact he.trans (residual_finish h.nonneg (h.amplitude r hr).2)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
