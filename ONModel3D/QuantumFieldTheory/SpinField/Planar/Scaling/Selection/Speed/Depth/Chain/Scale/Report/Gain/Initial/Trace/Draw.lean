module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Coin

/-! The joint law of a masked report can be sampled from the unmasked pair table by adjoining independent private draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset StatisticalMechanics Reference MeasureTheory
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

private theorem product_image {I : Type} [DecidableEq I] [Fintype I] [DecidableEq B]
    (π : I → A → B) (p : Law A) (F : (I → B) → ℝ) :
    (∑ y : I → B, (∏ i, ∑ a with π i a = y i, p.mass a) * F y) =
      ∑ x : I → A, (∏ i, p.mass (x i)) * F (fun i => π i (x i)) := by
  rw [← sum_fiberwise univ (fun x : I → A => fun i => π i (x i))]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_univ_sum,sum_mul]
  refine sum_congr ?_ ?_
  · ext x
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩
  intro x hx
  have he : (fun i => π i (x i)) = y := (mem_filter.mp hx).2
  rw [he]

variable {L N : ℕ}

def toss (U : Set Site) (z : Word (A × B) N) (w : Word A N) :
    Ladder.Table (A × B) (A × B) N := fun i => (z i,kept U i.val (z i) (w i))

def tape (p : Law A) (N : ℕ) : Law (Word A N) := Law.array fun _ => p

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : Sensor (A × B) 0 L) (p : Law A) (U : Set Site)

private theorem joint_formula (z : Word (A × B) N) (y : Word (A × B) N) :
    Ladder.joint Q (coin p U) ν (zipped z y) = entries (signalLaw ν Q) (box N) z *
      ∏ i, (coin p U i.val).prob (z i) (y i) := by
  rw [signal_entries]
  unfold Ladder.joint Ladder.cellLaw
  simp_rw [prod_mul_distrib]
  exact integral_mul_const _ _

theorem draw_sum (F : Ladder.Table (A × B) (A × B) N → ℝ) :
    (∑ x, Ladder.joint Q (coin p U) ν x * F x) =
      ∑ z : Word (A × B) N, entries (signalLaw ν Q) (box N) z *
        ∑ w : Word A N, (tape p N).mass w * F (toss U z w) := by
  rw [sum_zipped]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [joint_formula,mul_assoc,← mul_sum]
  exact congrArg (entries (signalLaw ν Q) (box N) z * ·)
    (product_image (fun i : ↥(box N) => kept U i.val (z i)) p (fun y => F (zipped z y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
