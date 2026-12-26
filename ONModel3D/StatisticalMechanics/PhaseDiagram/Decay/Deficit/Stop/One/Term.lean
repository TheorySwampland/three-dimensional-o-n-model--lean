module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Twin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Reply

/-! The terms of the actual single-column drift, in the form of the homogeneous
insertions. All have the same pre-step indicator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T}

namespace Column

variable (B : Column S V)

/-- The corrected noise with the cubic correction added back. -/
def raised : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k (Pair.value (T.raisedGlow B.Q B.F k ξ) a (Walk.blank V))

/-- The contribution of the cubic correction to the raised noise. -/
def cubic : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k
    (Pair.single 3 (T.reports B.Q k ξ) (T.readForm B.Q B.F k ξ) a (Walk.blank V))

/-- Insertion into the raised noise. -/
def linear (d : ℕ) : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k
    (Pair.single d (T.reports B.Q k ξ) (T.raisedGlow B.Q B.F k ξ) a (Walk.blank V))

/-- Two insertions into the old reading. -/
def double (d : ℕ) : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k
    (Pair.twin d (T.reports B.Q k ξ) (T.readForm B.Q B.F k ξ) a (Walk.blank V))

def main : Stream K V :=
  B.linear 1 + B.linear 2 + B.linear 3 + (1/2 : ℝ) • B.double 2 + (-1/2 : ℝ) • B.double 3

theorem raised_symmetric (ξ : Record K) (k : Fin K) : Lift.Symmetric (B.raised ξ k) := by
  intro r π z c
  rw [raised,raised,(T.natural_raisedGlow B.Q B.F k ξ).perm]

theorem raised_known (k : Fin K) : S.chance.tree.Known k.val fun ξ => B.raised ξ k := by
  intro ξ η he
  have hs : T.signal k ξ = T.signal k η := funext fun ω => T.signal_known k ω ξ η he
  have h₁ : T.raisedGlow B.Q B.F k ξ = T.raisedGlow B.Q B.F k η := by
    have hg : T.glowForm B.Q B.F k ξ = T.glowForm B.Q B.F k η := by
      funext a b
      simp only [Walk.glowForm,Walk.drift,hs,T.known_mean k.val he]
    have hr : T.reports B.Q k ξ = T.reports B.Q k η := by
      funext a b
      simp only [Walk.reports,Walk.responses,Walk.replySeries,hs,T.known_mean k.val he]
    have hf : T.readForm B.Q B.F k.val ξ = T.readForm B.Q B.F k.val η := by
      funext a b
      simp only [Walk.readForm,Walk.column,T.known_mean k.val he]
    rw [Walk.raisedGlow,Walk.raisedGlow,hg,hr,hf]
  funext a c
  simp only [raised,Low.upTo,S.known _ ξ η he,h₁]

theorem main_live {k : Fin K} {ξ : Record K} (h : k.val < S.time ξ) (a : Entry V) :
    B.main ξ k a () = T.mainTrail B.Q B.F k ξ a := by
  simp only [main,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linear,double,Low.upTo_of_lt h,
    Walk.mainTrail,Pair.singles]
  ring

theorem drift_live {k : Fin K} {ξ : Record K} (h : k.val < S.time ξ) (a : Entry V) :
    B.drift k ξ a = -B.main ξ k a () + T.pureTrail B.Q B.F k ξ (B.v k ξ) a +
      T.mixedTrail B.Q B.F k ξ (B.v k ξ) a := by
  rw [drift,Low.upTo_of_lt h,B.main_live h]
  exact T.trail_live S h _ _

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
