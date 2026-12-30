module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Window

/-! Averaging a function of a finite input first over private coins and
then over the spins gives the finite conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

open Tier (drop odds odds_mul)

variable {O : Sensor B 0 L} {n : ℕ}

def delivered (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (O : Sensor B 0 L)
    (b : X → B) (V : Finset Site) (f : (↥V → X) → ℝ) : (↥V → B) → ℝ :=
  poster (field ν D V) (field ν O V) (fun x => b ∘ x) f

theorem Reads.expect (h : Reads D O b) (ν : ProbabilityMeasure Ω)
    (f : (↥V → X) → ℝ) (x : ↥V → X) :
    expect (field ν D V) (fun z => b ∘ z) f x = delivered ν D O b V f (b ∘ x) :=
  (h.image ν V).expect f x

def onWord (f : Word X n → ℝ) (w : Site → X) (_ : Ω) : ℝ := f ((box n).restrict w)

variable [Nonempty X]

theorem onWord_local (f : Word X n → ℝ) : Local n (onWord f) := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun w => |f w|) univ_nonempty
  refine ⟨fun {w w'} h => ?_,fun _ => measurable_const,_,fun w _ => hx _ (mem_univ _)⟩
  have he : (box n).restrict w = (box n).restrict w' := funext fun i => h i.val i.property
  exact funext fun _ => congrArg f he

variable [Nonempty B]

omit [Fintype X] [Fintype B] [Nonempty X] [Nonempty B] in
theorem output_prod (b : X → B) (x : Word X n) (y : Word B n) :
    ∏ i, output b (x i) (y i) = if b ∘ x = y then 1 else 0 := by
  by_cases h : b ∘ x = y
  · rw [ite_eq_left h]
    exact prod_eq_one fun i _ => ite_eq_left (congrFun h i)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem drop_weight (D : Sensor X 0 L) (O : Sensor B 0 L) (b : X → B) (f : Word X n → ℝ)
    (y : Word B n) (σ : Ω) :
    O.weight y σ * drop D O (output b) n (onWord f) (extend y) σ =
      ∑ x : Word X n with b ∘ x = y, D.weight x σ * f x := by
  have he (i : ↥(box n)) : extend y i.val = y i := congrFun (restrict_extend y) i
  simp only [drop,onWord,restrict_extend,he,mul_sum,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  change ((∏ i, (O.read σ i.val).mass (y i)) * ∏ i, odds D O (output b) σ i.val (y i) (x i)) *
    f x = _
  rw [← prod_mul_distrib]
  simp only [odds_mul,prod_mul_distrib,output_prod,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rfl

variable [MeasurableSpace B] [MeasurableSingletonClass B]

theorem delivered_mean (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (O : Sensor B 0 L)
    (b : X → B) (f : Word X n → ℝ) :
    delivered ν D O b (box n) f = mean O ν n (drop D O (output b) n (onWord f)) := by
  funext y
  rw [delivered,poster,field_box,div_eq_iff (O.mass_pos ν y).ne',mul_comm,mean,O.posterior_mean]
  simp only [drop_weight]
  rw [integral_finsetSum _ fun x _ => ((D.weight_test x).integrable _).mul_const _]
  simp only [integral_mul_const,collect,field_box,Recovery.Letter.Sensor.mass]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
