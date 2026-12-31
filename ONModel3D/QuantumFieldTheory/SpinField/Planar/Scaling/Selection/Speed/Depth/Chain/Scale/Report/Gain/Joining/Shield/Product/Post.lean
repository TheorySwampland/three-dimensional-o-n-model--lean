module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Overlay

/-! Integrate the same private experiment at each fixed bottom
letter table. A remaining tilt can use any closed collection of
coordinates disjoint from this private experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Ordered

variable {I B Y : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A B} {J : Ordered I A Y} {S P : Finset I}
    {r : (∀ i, A i) → Y} {c f : (∀ i, A i) → ℝ}
    (h : K.Feeds J P S r)

include h

theorem Feeds.separate (b : B) (y : Y)
    (hc : Uses P c) (hf : Uses S f) :
    (K.law b).mean (fun w => (if r w = y then c w else 0) * f w) =
      (K.law b).mean (fun w => if r w = y then c w else 0) * (J.law y).mean f := by
  let d (w : ∀ i, A i) := if r w = y then c w else 0
  have hd : Uses P d := by
    intro w z hw
    unfold d
    rw [hc w z hw,h.reads w z hw]
  have hp : ((overlay h).law (b,y)).mean d = (K.law b).mean d :=
    local_change (K := overlay h) (J := K) (b := (b,y)) (y := b) rfl h.closed_input h.input
      (fun i hi => by simp only [overlay,ite_eq_right (disjoint_left.mp h.apart hi)]) hd
  have hs : ((overlay h).law (b,y)).mean f = (J.law y).mean f :=
    local_change (K := overlay h) (J := J) (b := (b,y)) (y := y) h.order.symm h.closed_output h.output
      (fun i hi => by simp only [overlay,ite_eq_left hi]) hf
  refine Eq.trans ?_ ((mean_mul (b,y) h.closed_input h.closed_output h.apart hd hf).trans
    (congrArg₂ (· * ·) hp hs))
  refine sum_congr rfl fun w _ => ?_
  by_cases he : r w = y
  · subst y
    rw [h.fiber_mass]
  simp only [d,ite_eq_right he,zero_mul,mul_zero]

variable [Fintype Y]

theorem Feeds.post (b : B) (hc : Uses P c) (f : Y → (∀ i, A i) → ℝ)
    (hf : ∀ y, Uses S (f y)) :
    (K.law b).mean (fun w => c w * f (r w) w) =
      (K.law b).mean (fun w => c w * (J.law (r w)).mean (f (r w))) := by
  have he (y : Y) := h.separate b y hc (hf y)
  let d (y : Y) (w : ∀ i, A i) := if r w = y then c w else 0
  have he' (y : Y) :
      (K.law b).mean (fun w => d y w * f y w) =
      (K.law b).mean (fun w => d y w * (J.law y).mean (f y)) :=
    (he y).trans ((K.law b).mean_mul_const (d y) _).symm
  have hh := sum_congr (s₁ := univ) rfl (fun y _ => he' y)
  rw [← Law.mean_sum _ _ (fun y w => d y w * f y w),
    ← Law.mean_sum _ _ (fun y w => d y w * (J.law y).mean (f y))] at hh
  simpa only [d,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using hh

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
