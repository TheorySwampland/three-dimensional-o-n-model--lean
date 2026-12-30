module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Wick
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Euclidean
import Mathlib.Tactic.Ring

/-! Convert the cumulative time coordinates on a Wick-rotated ordered
configuration into an ordered list of positive gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction
open Equator.Rigid.Special.Axis.Probe (chain gaps increments increments_zero increments_succ)

variable {k : ℕ}

private def orderedSteps (t : ℝ) (s : Fin k → ℝ) (U : Fin k → Cut) : Steps :=
  List.ofFn fun i => (if i.val = 0 then s i - t else increments s i,U i)

private theorem orderedSteps_cons (t : ℝ) (s : Fin (k+1) → ℝ)
    (U : Fin (k+1) → Cut) :
    orderedSteps t s U = (s 0-t,U 0) :: orderedSteps (s 0) (Fin.tail s) (Fin.tail U) := by
  rw [orderedSteps,List.ofFn_succ,orderedSteps]
  simp only [Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false]
  congr 1
  congr 1
  funext j
  apply Prod.ext
  · cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      cases j using Fin.cases with
      | zero => rw [increments_succ]; rfl
      | succ i => simp only [increments_succ,Fin.val_succ,Nat.succ_ne_zero,ite_false]; rfl
  · rfl

private theorem observe_orderedSteps (T : Probe.Traces hm) (t : ℝ) (s : Fin k → ℝ) (U : Fin k → Cut)
    (ω : Field 2) :
    observe T (orderedSteps t s U) t ω =
      ∏ i, (T.observation (U i).letter (U i).pos).value (move (Pi.single 0 (s i)) ω) := by
  induction k generalizing t with
  | zero => simp [orderedSteps,observe]
  | succ k ih =>
    rw [orderedSteps_cons,observe,show t+(s 0-t) = s 0 by ring,ih,Fin.prod_univ_succ]
    rfl

private theorem orderedSteps_zero (s : Fin k → ℝ) (U : Fin k → Cut) :
    orderedSteps 0 s U = List.ofFn (fun i => (increments s i,U i)) := by
  unfold orderedSteps
  congr 1
  funext i
  by_cases hi : i.val = 0 <;> simp [increments,hi]

omit [CompleteSpace H] in
private theorem chain_eq (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H)
    (z : Fin k → ℂ) (d : Fin k → ℝ) (U : Fin k → Cut)
    (hC : ∀ i, z i = ((d i:ℝ):ℂ)*Complex.I) :
    chain C Ω k z (fun i => B (U i)) =
      act C B (List.ofFn fun i => (d i,U i)) Ω := by
  induction k with
  | zero => simp [chain,act]
  | succ k ih =>
    rw [chain,List.ofFn_succ,act,hC 0,mul_apply_eq_comp,mul_apply_eq_comp]
    exact congrArg (fun v => C (((d 0:ℝ):ℂ)*Complex.I) (B (U 0) v))
      (ih (Fin.tail z) (Fin.tail d) (Fin.tail U) (fun i => hC i.succ))

theorem Wick.amplitude (h : Wick T C Ω B) (U : Fin k → Cut)
    {y : Config 2 k} (hy : y ∈ orderedPositiveTimeRegion 2 k) :
    Probe.amplitude C Ω (fun i => B (U i)) (wickRotate y) =
      ((∫ w, ∏ i, (T.observation (U i).letter (U i).pos).value
        (move (Pi.single 0 (y i 0)) w) ∂Q.toMeasure : ℝ) : ℂ) := by
  let s (i : Fin k) := y i 0
  have hsteps : ∀ b ∈ orderedSteps 0 s U, 0 < b.1 := by
    rw [orderedSteps_zero]
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact Transfer.increments_pos hy i
  rw [Probe.amplitude,chain_eq C Ω B _ (increments s) U (Transfer.gaps_wickRotate y),
    ← orderedSteps_zero,h.expect _ hsteps]
  simp only [observe_orderedSteps,s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
