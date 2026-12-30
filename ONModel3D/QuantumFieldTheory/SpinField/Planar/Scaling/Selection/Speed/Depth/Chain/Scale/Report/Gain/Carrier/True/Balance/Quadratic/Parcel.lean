module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A likelihood estimate on a fine word passes to every common
observation. Only one high moment is lost in taking the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Taylor (logChange)
open scoped Classical

variable {P : Precision} {i j k n : ℕ} {X I J : Type} [Fintype X]
    {p q : Law X} {f g h : X → ℝ} {u : X → I} {M B : ℝ}

variable {Y : Type} [Fintype Y] {p' q' : Law Y} {a : X → Y} {d : ℝ}

theorem Close.output_moment (h : Close p q (2*k) B d) (hk : 0 < k) (hd : 0 < d)
    (hp : Image p p' a) (hq : Image q q' a) :
    Moment p' (2*k) (2*(2*d+charge B d)) (logChange p' q') := by
  have hk' : 0 < 2*k := by omega
  have hg := (h.left.lower hd hk' (by omega)).post hk' a
  have hh := hg.sub (h.entropy hk' a) hk'
  rw [← hp.moment]
  refine hh.dom fun x => le_of_eq (congrArg abs ?_)
  have hs : logChange p' q' (a x) = score p q a x := by
    rw [logChange,score,weight,weight,hp _,hq _]
  rw [hs]
  unfold innovation
  rw [expect_sub,expect_known p (sees_score p q a)]
  ring

theorem Close.output (h : Close p q (2*k) B d) (hk : 0 < k) (hd : 0 < d)
    (hp : Image p p' a) (hq : Image q q' a) :
    Close p' q' k B (2*(2*d+charge B d)) := by
  refine ⟨h.nonneg,fun y => ?_,h.output_moment hk hd hp hq,
    (h.swap.output_moment hk hd hq hp).flip⟩
  obtain ⟨x,rfl⟩ := hp.surj y
  have he := score_bound a h.uniform x
  rw [score,weight,weight,hp _,hq _] at he
  exact he

/-- Sufficient control of exceptional atoms for changing the law of a bounded word. -/
def Parcel (P : Precision) (p q : Law X) (k n : ℕ) : Prop :=
  ∃ t M, Moment q (t*k) M (logChange p q) ∧ (2*M)^t ≤ P.err n

theorem Parcel.apply (h : Parcel P p q k n) (hf : Moment p k (P.err i) f) (hk : 0 < k)
    (hb : ∀ x, |f x| ≤ P.H^j) :
    Moment q k (P.err (max i (j+n)+1)) f := by
  obtain ⟨t,M,hd,hM⟩ := h
  exact hf.transfer hk hb hd hM

theorem Parcel.mono (h : Parcel P p q k i) (he : i ≤ j) : Parcel P p q k j := by
  obtain ⟨t,M,hd,hM⟩ := h
  exact ⟨t,M,hd,hM.trans (P.err_mono he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
