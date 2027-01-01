module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Nest

/-! Evaluate the original kernel on the small chart and keep only outputs whose graph and occupied sites remain in that chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

def restrictTest (W : Finset Site) (f : Table.Map (State I Z F u r X)) :
    Table.Map (State I Z F u r W) :=
  N.pull (trim X) (retain X) (measurable_trim X) (measurable_retain X)
    zero_le_one (retain_bound X) f

def restrictMass (X : Finset Site) :
    N (State I Z F u r W) →L[ℝ] N (State I Z F u r X) :=
  N.push (trim X) (retain X) (measurable_trim X) (measurable_retain X)
    zero_le_one (retain_bound X)

theorem restrict_eval (f : Table.Map (State I Z F u r X)) (μ : N (State I Z F u r W)) :
    N.eval _ (restrictMass X μ) f = N.eval _ μ (restrictTest W f) :=
  N.eval_push ..

theorem restrict_apply (f : Table.Map (State I Z F u r X)) (w : State I Z F u r W) :
    restrictTest W f w = retain X w * f (trim X w) :=
  N.pull_apply ..

variable [Fintype I] [DecidableEq I] [Fintype Z]
    (P : Kernels I Z F u r W η θ B C K) (h : X ⊆ W)

def shrink : Record F (State I Z F u r X) η θ (B+K) W where
  graph w := w.2.2.val
  measured := measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  used := used
  run a i w := restrictMass X (run P a i (nest h w))
  one := (record P).one
  room := (record P).room
  test a i f := by
    simp only [restrict_eval]
    exact (Trace.test P a i (restrictTest W f)).comp (measurable_nest h)
  support a i w := by
    intro f hf
    rw [restrict_eval]
    refine (record P).support a i (nest h w) _ fun y hy => ?_
    rw [restrict_apply,hf (trim X y) hy,mul_zero]
  cost a ha hb i w :=
    ((restrictMass X).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (N.norm_push_le ..)).trans
        (Trace.cost P ha hb i (nest h w)))

theorem shrink_closed : (shrink P h).closed := by
  intro a d ha hd hd' i w f g he
  simp only [shrink,restrict_eval]
  refine closed P a d ha hd hd' i (nest h w) _ _ fun y => ?_
  rw [restrict_apply,restrict_apply]
  by_cases hy : tracked y ⊆ X ∧ Carrier F u r X y.2.2.val
  · rw [retain,ite_eq_left hy,one_mul,one_mul]
    have hv : (trim X y).2.2.val = y.2.2.val := by
      rw [trim,Acceleration.Start.Local.clip,dite_eq_left hy.2]
    have hh := he (trim X y)
    simp only [shrink,hv] at hh
    exact hh
  rw [retain,ite_eq_right hy,zero_mul,zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
