module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Keep
import Mathlib.Tactic.Ring

/-! Keep all reports already disclosed at each stage. The sum
of the negative conditional logs and the joint private log is the
finite source before prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable [Fintype X] [Fintype Y]

/-- Sum of the negative logarithms of the conditional readings. -/
def fee (μ : Schedule) (p : Law (↥V → X)) (x : ↥V → X) (v : Site) :
    List (Stage X) → ℝ
  | [] => 0
  | s :: l => μ.change V v (fun S => log (s.prob p x S)) + fee μ p x v l

theorem fee_pull (μ : Schedule) {p : Law (↥V → X)} {q : Law (↥V → Y)} {f : X → Y}
    (h : Image p q (fun y => f ∘ y)) (x : ↥V → X) (v : Site) (l : List (Stage Y)) :
    fee μ p x v (l.map (fun s => s.pull f)) = fee μ q (f ∘ x) v l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons,fee,fee,ih]
    exact congrArg (· + _) (congrArg (μ.change V v) (funext fun S =>
      congrArg log (s.image h x S)))

variable [Fintype F] [Fintype U]

def score (μ : Schedule) (l : List (Stage (F × U))) (p : Law (↥V → F))
    (K : F → Law U) (v : ↥V) (x : ↥V → F × U) :=
  log ((K (x v).1).mass (x v).2) + fee μ (tape p K) x v.val l

def prior (F : Type) (l : List (Stage (C × U))) : List (Stage (F × C × U)) :=
  first F (C × U) :: l.map (fun s => s.pull Prod.snd)

variable [Fintype C]

theorem score_prior (μ : Schedule) (l : List (Stage (C × U))) (p : Law (↥V → F))
    (K : F → Law C) (J : C → Law U) (v : ↥V) (x : ↥V → F × C × U) :
    score μ (prior F l) p (extendBy K J) v x =
      μ.change V v.val (page K V p (front x) V) +
      score μ l (p.bind (batch K)) J v (Prod.snd ∘ x) := by
  rw [score,prior,fee,fee_pull μ (f := Prod.snd) (tail_image p K J),
    ← keep_exchange μ p K J x v,score]
  have he : (extendBy K J (x v).1).mass (x v).2 =
      (K (x v).1).mass (x v).2.1 * (J (x v).2.1).mass (x v).2.2 := rfl
  rw [he,Real.log_mul ((K _).positive _).ne' ((J _).positive _).ne']
  simp only [Function.comp_apply]
  ring

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
