module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Transfer

/-! Changing the private part of a wall scales its whole fiber
by one positive constant. The exterior law is therefore unchanged. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open scoped Classical

variable {X W E : Type} [Fintype X] {p : X → ℝ} {w : X → W} {e : X → E}
    {i j : W} {f g : X → X} {a b : ℝ}

structure Change (w : X → W) (e : X → E) (i j : W) (f g : X → X) : Prop where
  wall : ∀ x, w x = i → w (f x) = j
  outside : ∀ x, w x = i → e (f x) = e x
  back : ∀ x, w x = i → g (f x) = x

theorem Change.sum (h : Change w e i j f g) (h' : Change w e j i g f)
    (hr : ∀ x, w x = i → p x * a = p (f x) * b) (φ : E → ℝ) :
    (∑ x with w x = i, p x * φ (e x)) * a =
      (∑ x with w x = j, p x * φ (e x)) * b := by
  rw [sum_mul,sum_mul]
  refine sum_bij' (fun x _ => f x) (fun y _ => g y)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,h.wall x (mem_filter.mp hx).2⟩)
    (fun y hy => mem_filter.mpr ⟨mem_univ _,h'.wall y (mem_filter.mp hy).2⟩)
    (fun x hx => h.back x (mem_filter.mp hx).2) (fun y hy => h'.back y (mem_filter.mp hy).2) ?_
  intro x hx
  have hi := (mem_filter.mp hx).2
  rw [h.outside x hi,mul_right_comm,hr x hi,mul_right_comm]

theorem Change.same (h : Change w e i j f g) (h' : Change w e j i g f)
    (ha : 0 < a) (hb : 0 < b) (hr : ∀ x, w x = i → p x * a = p (f x) * b) :
    Trace.conditional univ p w e i = Trace.conditional univ p w e j := by
  have hd : Trace.mass univ p w i * a = Trace.mass univ p w j * b := by
    simpa only [Trace.mass,mul_one] using h.sum h' hr (fun _ => 1)
  funext z
  have hn : Trace.mass univ p (Trace.joint w e) (i,z) * a = Trace.mass univ p (Trace.joint w e) (j,z) * b := by
    simpa only [Trace.mass,Trace.joint,Prod.mk.injEq,sum_filter,mul_ite,mul_one,mul_zero,ite_and]
      using h.sum h' hr (fun y => if y = z then 1 else 0)
  unfold Trace.conditional
  rw [← mul_div_mul_right _ _ ha.ne',hd,hn,mul_div_mul_right _ _ hb.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
