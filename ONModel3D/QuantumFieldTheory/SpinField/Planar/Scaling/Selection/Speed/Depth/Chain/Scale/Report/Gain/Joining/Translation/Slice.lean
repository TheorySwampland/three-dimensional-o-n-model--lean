module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Trial
import Mathlib.Tactic.Ring

/-! The first sheet is the actual finite microscopic product. Pull out a single parameter from each selected weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

open Reference Reflect.Readout
open Vacuum (average)

variable {A : Type} [MeasurableSpace A] (T : Translation.Tilt A) (t : ℂ)

def atom (i : Site) (x : ↥T.zone → A) := Vacuum.initial T t i x / t

theorem times (i : Site) : Vacuum.initial T t i = t • atom T t i := by
  funext x
  change Vacuum.initial T t i x = t * (Vacuum.initial T t i x / t)
  by_cases ht : t = 0
  · subst t
    simp [Vacuum.initial,T.zero]
  rw [mul_div_cancel₀ _ ht]

def sheet (s : Finset Site) : (↥T.zone → A) → ℂ :=
  ∏ i ∈ s, (1 + Vacuum.initial T t i)

def choice (s : Finset Site) : (↥T.zone → A) → ℂ :=
  ∏ i ∈ s, atom T t i

theorem spread (s : Finset Site) :
    sheet T t s = ∑ v ∈ s.powerset, (∏ _i ∈ v, t) • choice T t v := by
  rw [sheet,prod_one_add]
  refine sum_congr rfl fun v _ => ?_
  funext x
  rw [Finset.prod_apply,Pi.smul_apply,smul_eq_mul,choice,Finset.prod_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => congrFun (times T t i) x

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

def marked (f : Test A) (x : ↥T.zone → A) := (f (Translation.complete T.zone x):ℂ)

def observe (f : Test A) (F : (↥T.zone → A) → ℂ) :=
  average T (marked T f * F) / T.partition t

theorem observe_eq {f : Test A} (hf : Reads T.zone f) :
    T.mean ∅ f t = observe T t f (sheet T t T.zone) := by
  have hh : DependsOn (T.pay ∅) (↑T.zone : Set Site) := by
    simpa only [sdiff_empty] using T.pay_support ∅
  have hm : DependsOn (fun w z => (f w:ℂ) * T.pay ∅ w z) (↑T.zone : Set Site) := by
    intro u v h
    dsimp only
    rw [hf.support h,hh h]
  rw [Translation.Tilt.mean,scan_eq T.base hm,Finset.sum_apply,observe]
  change _ = (∑ x, (entries T.base T.zone x:ℂ) * (marked T f x * sheet T t T.zone x)) / _
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Translation.Tilt.pay,Translation.Tilt.raw,sdiff_empty,sheet,Finset.prod_apply,
    mul_div_assoc,mul_div_assoc]
  have he (i : Site) (hi : i ∈ T.zone) :
      T.u i (Translation.complete T.zone x i) t = Vacuum.initial T t i x := by
    simp only [Translation.complete,Vacuum.initial,dite_eq_left hi]
  rw [prod_congr rfl (fun i hi => congrArg (1 + ·) (he i hi))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
