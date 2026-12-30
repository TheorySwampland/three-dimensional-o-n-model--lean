module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Walk
import Mathlib.Tactic.Linarith

/-! Iterate actual scalar corrections until the defect has acquired
enough decay. Every step keeps the estimate at every sample rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

variable {p : Control} {ν : Grid.Law} {R M x B : ℝ} {V : Fin 3 → Observable} {a : ℝ → ℝ}
    {A Z : Observable}

def Moving (p : Control) (ν : Grid.Law) (R M : ℝ) (V : Fin 3 → Observable) (a : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ A, Form ν R x A ∧ Paid p R a x A ∧
    ∀ r ∈ Ioc 0 p.c, m (shell R x) (defect R V A) ≤ envelope p M x r (a r)

def Frozen (p : Control) (ν : Grid.Law) (R M : ℝ) (V : Fin 3 → Observable) (a : ℝ → ℝ)
    (A : Observable) (x : ℝ) : Prop :=
  Form ν R x A ∧ Paid p R a x A ∧ ∀ y ≥ x, ∀ r ∈ Ioc 0 p.c,
    m (shell R y) (defect R V A) ≤ p.vector * (a r * exp (-8*(p.c*M)))

namespace Data

theorem pay (h : Data p ν R M V a) (hx : x ∈ Icc (-M) M) (hB : B ∈ Icc 4 p.C)
    (hs : Scaled ν (shell R x) B p.δ p.C) (hf : Form ν R x A) (hA : Paid p R a x A)
    (hZ : Form ν R x Z) (hz : prediction Z ⌊shell R x⌋₊ ≤ p.C * m (shell R x) (defect R V A))
    (hy : ∀ r ∈ Ioc 0 p.c, m (shell R x) (defect R V A) ≤ p.vector * budget 4 x r (a r)) :
    Paid p R a (x+log B) (correct x A Z) := by
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB.1
  have hl : x ≤ x+log B := le_add_of_nonneg_right (log_nonneg (le_trans (by norm_num) hB.1))
  have ht := h.transfer x hx Z (hZ.read h.positive) _ hl
  have hu := correction_bound h.free h.positive hb p.pos.le (h.large _ hx)
    hs (h.localize _ hx) hf hZ hz ht
  exact fun r hr => hu.trans (scalar_step hB (h.size_pos hr).le hr (hA r hr)
    (hy r hr) (h.initial x hx r hr))

theorem start (h : Data p ν R M V a) : Moving p ν R M V a (-M) := by
  refine ⟨0,Form.zero ..,fun r hr => ?_,fun r hr => ?_⟩
  · rw [prediction_zero]
    exact mul_nonneg p.scalar_pos.le (budget_nonneg _ _ _ (h.size_pos hr).le)
  · rw [defect,grad_zero,smul_zero,add_zero]
    exact (h.initial _ ⟨le_rfl,neg_le_self h.nonneg⟩ _ hr).trans (Primitive.initial _ _ _ _)

theorem advance (h : Data p ν R M V a) (hx : x ∈ Icc (-M) 0) (hm : Moving p ν R M V a x) :
    ∃ B ∈ Icc 4 p.C, Moving p ν R M V a (x+log B) := by
  have hx' : x ∈ Icc (-M) M := ⟨hx.1,hx.2.trans h.nonneg⟩
  obtain ⟨A,hf,hA,hy⟩ := hm
  obtain ⟨B,hB,hs⟩ := h.scale x hx'
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB.1
  have hl : x ≤ x+log B := le_add_of_nonneg_right (log_nonneg (le_trans (by norm_num) hB.1))
  obtain ⟨Z,hZ,hz,he⟩ := removal h.free h.positive hb (h.large _ hx') hs
    (h.localize _ hx') h.polar (exp_pos _).le (h.curl x hx') hf
  refine ⟨B,hB,correct x A Z,(hf.update hZ).mono h.positive hl,
    h.pay hx' hB hs hf hA hZ hz ?_,fun r hr => ?_⟩
  · exact fun r hr => (hy r hr).trans (early_budget h.nonneg hx (h.amplitude r hr).1 hr)
  · exact he.trans (decay_step hB (h.size_pos hr).le hr (hy r hr))

theorem freeze (h : Data p ν R M V a) :
    ∃ x ∈ Icc (-M) (-(p.c*M)), ∃ A, Frozen p ν R M V a A x := by
  have hp := mul_nonneg p.rate.le h.nonneg
  have hu : -M ≤ -2*(p.c*M) := by linarith only [p.room h.nonneg,hp]
  obtain ⟨x,hx,hl,A,hf,hA,hy⟩ := p.walk hu h.start fun z hz _ hm =>
    h.advance ⟨hz.1,by linarith only [hz.2,hp]⟩ hm
  have hstop : x ∈ Icc (-3*(p.c*M)) 0 :=
    ⟨by linarith only [hl,h.room],by linarith only [hx.2,hp]⟩
  have hx' : x ∈ Icc (-M) M := ⟨hx.1,hstop.2.trans h.nonneg⟩
  refine ⟨x,⟨hx.1,by linarith only [hx.2,hp]⟩,A,hf,hA,fun y hxy r hr => ?_⟩
  have he := (hy r hr).trans (stop_bound h.nonneg hstop (h.amplitude r hr).1 hr)
  rw [Control.vector,mul_assoc]
  exact (h.defect_transfer hx' hf hxy).trans (mul_le_mul_of_nonneg_left he p.pos.le)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
