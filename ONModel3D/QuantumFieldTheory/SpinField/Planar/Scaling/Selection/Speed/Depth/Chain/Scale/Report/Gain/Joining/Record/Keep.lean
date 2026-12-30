module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Insert
import Mathlib.Tactic.Ring

/-! Later reports on the same site remain fixed while the next
fine letter is exposed. Their likelihood cancels for the original
channel by its conditional product law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable [Fintype F] [Fintype C] [Fintype U]

/-- A fixed already observed continuation has probability independent
of which fine sites have been revealed. -/
theorem keep (p : Law (↥V → F)) (K : F → Law C) (J : C → Law U)
    (x : ↥V → F × C × U) (S : Finset Site) :
    (first F (C × U)).prob (tape p (extendBy K J)) x S =
      (first F C).prob (tape p K) (front x) S *
        (batch J (fun i => (x i).2.1)).mass (fun i => (x i).2.2) := by
  rw [Stage.prob,tape_mean,Stage.prob,tape_mean]
  generalize hx : (batch J (fun i => (x i).2.1)).mass (fun i => (x i).2.2) = a
  simp only [Law.mean]
  rw [sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_assoc]
  refine congrArg (p.mass w * ·) ((selected (extendBy K J) S x w).trans ?_)
  rw [batch_extend]
  have hu : (tape (batch K w) J).mass (Prod.snd ∘ x) =
      (batch K w).mass (Prod.snd ∘ front x) * a := by rw [← hx]; rfl
  refine Eq.trans ?_ (congrArg (· * a) (selected K S (front x) w).symm)
  rw [hu,ite_mul,zero_mul]
  rfl

theorem keep_exchange (μ : Schedule) (p : Law (↥V → F)) (K : F → Law C)
    (J : C → Law U) (x : ↥V → F × C × U) (v : ↥V) :
    log ((K (x v).1).mass (x v).2.1) +
      μ.change V v.val (fun S => log ((first F (C × U)).prob (tape p (extendBy K J)) x S)) =
      μ.change V v.val (page K V p (front x) V) := by
  refine Eq.trans ?_ (exchange_stage μ p K (front x) v)
  refine congrArg (_ + ·) (μ.congr v.property fun S _ _ => ?_)
  dsimp only
  rw [keep,keep,Real.log_mul (Stage.pos ..).ne' (Law.positive ..).ne',
    Real.log_mul (Stage.pos ..).ne' (Law.positive ..).ne']
  ring

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
