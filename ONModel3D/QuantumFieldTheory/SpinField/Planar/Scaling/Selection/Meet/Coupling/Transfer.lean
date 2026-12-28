module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Block
import Mathlib.Tactic.Abel

/-! Explicit stable, unstable and neutral components for the coupled
potential and reading. The temporary pin can be changed by any finite
linear isomorphism before the physical detector is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

open Green Resolvent Real Filter Finset
open scoped Topology

open Posterior (current nextLayer)

variable {E F S U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F} {P : E →L[ℝ] X}
    {ρ K c : ℝ}

/-- Forward potential on its own, with auxiliary projection P. -/
abbrev Potential (S U : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (A : E →L[ℝ] E) (P : E →L[ℝ] X)
    (ρ K : ℝ) := Trichotomy S U A (ContinuousLinearMap.id ℝ E) P ρ K

variable {T : Potential S U A P ρ K}

theorem invariant (h : SplitRight T) (x : E) : P (A x) = P x := by
  have he : T.anchor (P (A x)) = T.anchor (P x) := (T.right (A x)).symm.trans (T.left x)
  rw [← h.pin (P (A x)),he,h.pin]

def reverse (T : Potential S U A P ρ K) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ℝ) : U × F →L[ℝ] E × F :=
  (T.reverse.comp (ContinuousLinearMap.fst ℝ U F)).prod
    (c⁻¹ • ContinuousLinearMap.snd ℝ U F)

def past (T : Potential S U A P ρ K) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : E × F →L[ℝ] S := T.past.comp (ContinuousLinearMap.fst ℝ E F)

def feed (T : Potential S U A P ρ K) (B : E →L[ℝ] F) :=
  (B.comp T.reverse).comp T.backward

def pin (P : E →L[ℝ] X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : X ≃L[ℝ] X) :=
  (e.toContinuousLinearMap.comp P).comp (ContinuousLinearMap.fst ℝ E F)

/-- Backward readings over the forward-decaying and neutral modes.
Unstable components will instead be handled by the reverse recursion. -/
structure Readings (T : Potential S U A P ρ K) (B : E →L[ℝ] F) (C : F →L[ℝ] F) where
  stable : S →L[ℝ] F
  central : X →L[ℝ] F
  step : ∀ u, stable u = B (T.inject u) + C (stable (T.forward u))
  fixed : ∀ x, central x = B (T.anchor x) + C (central x)

namespace Readings

variable (b : Readings T B C)

def obtainReading := b.stable.comp T.past + b.central.comp P

def lift := T.anchor.prod b.central

def inject := T.inject.prod b.stable

def anchor (e : X ≃L[ℝ] X) := b.lift.comp e.symm.toContinuousLinearMap

def neutral := b.lift.comp (P.comp (ContinuousLinearMap.fst ℝ E F))

/-- Subtract the posterior response to the two already solved
modes before propagating the remaining reading backwards. -/
def future (c : ℝ) : E × F →L[ℝ] U × F :=
  let G := ContinuousLinearMap.fst ℝ E F
  (T.future.comp G).prod
    (c • (((B.comp T.reverse).comp (T.future.comp G) - ContinuousLinearMap.snd ℝ E F) -
      C.comp (b.obtainReading.comp G)))

theorem future_apply (c : ℝ) (x : E × F) :
    b.future c x = (T.future x.1,c • (B (T.reverse (T.future x.1)) - x.2 -
      C (b.obtainReading x.1))) := rfl

theorem anchor_apply (e : X ≃L[ℝ] X) (x : X) :
    b.anchor e x = (T.anchor (e.symm x),b.central (e.symm x)) := rfl

theorem anchor_pin (e : X ≃L[ℝ] X) (x : E × F) :
    b.anchor e (pin P F e x) = b.lift (P x.1) := by
  change b.lift (e.symm (e (P x.1))) = _
  rw [e.symm_apply_apply]

theorem current_reading (h : SplitRight T) (x : E) :
    B (T.reverse (T.future (A x))) - B x - C (b.obtainReading (A x)) = -b.obtainReading x := by
  have he : T.inject (T.past x) + T.reverse (T.future (A x)) + T.anchor (P x) = x :=
    T.split x
  have hb := congrArg B he
  rw [map_add,map_add] at hb
  change _ - _ - C (b.stable (T.past (A x)) + b.central (P (A x))) =
    -(b.stable (T.past x) + b.central (P x))
  have hp : T.forward (T.past x) = T.past (A x) := T.propagate x
  rw [← hb,← hp,invariant h,map_add,b.step (T.past x)]
  conv_rhs => rw [b.fixed (P x)]
  abel

theorem future_current (h : SplitRight T) (c : ℝ) (x : E × F) :
    b.future c (current A B x) =
      (T.future (A x.1), c • (x.2 - b.obtainReading x.1)) := by
  rw [future_apply]
  change (T.future (A x.1), c • (B (T.reverse (T.future (A x.1))) - (B x.1 - x.2) -
      C (b.obtainReading (A x.1)))) = _
  congr 2
  have he := b.current_reading h x.1
  calc
    _ = x.2 + (B (T.reverse (T.future (A x.1))) - B x.1 - C (b.obtainReading (A x.1))) := by abel
    _ = _ := by rw [he,sub_eq_add_neg]

theorem split (h : SplitRight T) (hc : c ≠ 0) (e : X ≃L[ℝ] X) (x : E × F) :
    b.inject (past T F (nextLayer E C x)) + reverse T F c (b.future c (current A B x)) +
      b.anchor e (pin P F e x) = x := by
  rw [b.anchor_pin,b.future_current h]
  apply Prod.ext
  · exact T.split x.1
  change b.stable (T.past x.1) + c⁻¹ • (c • (x.2 - b.obtainReading x.1)) + b.central (P x.1) = _
  rw [inv_smul_smul₀ hc]
  change b.stable (T.past x.1) + (x.2 - (b.stable (T.past x.1)+b.central (P x.1))) +
    b.central (P x.1) = _
  abel

theorem return_step (h : SplitRight T) (c : ℝ) (x : E × F) :
    backward T.backward (feed T B) C c (b.future c (current A B x)) =
      b.future c (nextLayer E C x) := by
  rw [b.future_current h,backward_apply,b.future_apply]
  have he : T.backward (T.future (A x.1)) = T.future x.1 := T.return_step x.1
  change (T.backward (T.future (A x.1)), c • B (T.reverse (T.backward (T.future (A x.1)))) +
      C (c • (x.2 - b.obtainReading x.1))) =
    (T.future x.1, c • (B (T.reverse (T.future x.1)) - -C x.2 - C (b.obtainReading x.1)))
  rw [he,map_smul,map_sub,sub_neg_eq_add,smul_sub,smul_sub,smul_add,add_sub_assoc]

end Readings

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling
