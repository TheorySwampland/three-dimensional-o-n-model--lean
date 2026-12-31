module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Link

/-! Generate a mixed report first, then the private tail of the
active letter. At unselected sites the missing fine letter is
sampled from the exact posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Carrier.Tier (pairLaw)
open Carrier.Balance (attach attach_mean extendBy)
open UniqueCFT.Report (Law)
open scoped Classical

namespace Lottery

variable {F C E : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] (p : Law F) (K : F → Law C) (J : C → Law E)

def tail (fine : Bool) (x : F × C) : Law (C × E) :=
  if fine then extendBy K J x.1 else (K x.1).pair (J x.2)

def complete (fine : Bool) (x : F × C) (y : C × E) (z : F) : F × C × E :=
  if fine then (x.1,y) else (z,x.2,y.2)

omit [Nonempty F] [Nonempty C] in
theorem reverse (f : F → C → ℝ) :
    (p.bind K).mean (fun y => (p.posterior K y).mean (fun x => f x y)) =
      p.mean fun x => (K x).mean (f x) := by
  rw [Law.mean]
  simp_rw [Law.posterior_mean]
  simp only [Law.mean,mul_sum]
  rw [sum_comm]

private theorem fine_mean (f : F → ℝ) :
    (pairLaw true p (p.bind K)).mean (fun x => f x.1) = p.mean f := by
  have hc : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Law.mean,Fintype.sum_prod_type,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  simp only [pairLaw,ite_true,sum_const,card_univ,nsmul_eq_mul]
  field_simp

private theorem coarse_mean (f : C → ℝ) :
    (pairLaw false p (p.bind K)).mean (fun x => f x.2) = (p.bind K).mean f := by
  have hc : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Law.mean,Fintype.sum_prod_type_right,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  simp only [pairLaw,Bool.false_eq_true,ite_false,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem recover (d : Bool) (f : F × C × E → ℝ) :
    (pairLaw d p (p.bind K)).mean (fun x => (tail K J d x).mean fun y =>
      (p.posterior K x.2).mean fun z => f (complete d x y z)) =
    (attach p (extendBy K J)).mean f := by
  cases d
  · simp only [tail,complete,Bool.false_eq_true,ite_false,Law.pair_mean,Law.mean_const]
    rw [coarse_mean p K (fun c => (J c).mean fun y => (p.posterior K c).mean fun z => f (z,c,y))]
    have he (x : C) :
        (J x).mean (fun y => (p.posterior K x).mean (fun z => f (z,x,y))) =
          (p.posterior K x).mean (fun z => (J x).mean (fun y => f (z,x,y))) := by
      simp only [Law.mean,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    simp_rw [he]
    rw [reverse p K (fun z c => (J c).mean fun y => f (z,c,y))]
    simp only [extendBy,attach_mean]
  simp only [tail,complete,ite_true,Law.mean_const]
  rw [fine_mean p K (fun x => (extendBy K J x).mean fun y => f (x,y)),attach_mean]

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
